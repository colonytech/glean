// OS transport for compiler/{wire,io,scan}.glean. stdout owns a complete
// product, stderr a length-prefixed GSD1 record. the input stays with the caller.
// GSF1: (path size, path, source size, bytes)* then a zero path size.
// Both sizes are eight bytes, least significant first. GSC1 retains the
// same framing and pairs every source byte with its mark. GSD1 gives the
// decimal length of its body in bytes, a space, the body and a newline.
// frame and payload count accepted wire and source bytes. pending counts
// bytes read into the page that the reader has yet to accept. staged counts
// product bytes, split into those delivered and those released on failure.
#include "tool.h"
#include <inttypes.h>
#include "reader.h"

enum { PAGE = 4096 };
// The fields of source_wire start at zero.
enum { HEADER, PATHLEN, PATHNAME, SIZEWORD, DATA, TAG, DONE };
static const source_scan empty_scan;
static const source_frame empty_frame;
static const source_wire empty_wire;
static FILE *out;
// One transfer page, reused for input and delivery. The stage is not on this page.
static unsigned char block[PAGE];
static int packing, restore;
static uint64_t members, bytes, crossed, staged, sent, reads_in;
static size_t unread;
static int64_t phase, depth, line, col, tailbytes, previous;
static int64_t field, left = 4, prefixword;
static int pending[3], marks[3], waiting;

// The stage is a private product spool on the host. Account for it on refusal
// too. The receiver can distinguish a failed write from an uncommitted input.
static void report(int code, const char *why) {
    char record[512];
    int n = snprintf(record, sizeof record,
        "code=%d field=%" PRId64 " members=%" PRIu64 " line=%" PRId64 " column=%" PRId64
        " frame=%" PRIu64 " payload=%" PRIu64 " staged=%" PRIu64 " retained=%" PRIu64
        " discarded=%" PRIu64 " reads=%" PRIu64 " pending=%zu %s",
        code, field, members, line, col, crossed, bytes, staged, sent, staged - sent, reads_in, unread, why);
    if (n < 0 || (size_t)n >= sizeof record || fprintf(stderr, "GSD1 %d %s\n", n, record) < 0 || fflush(stderr))
        exit(1);
}
static void refuse(int code) {
    static const char *why[] = {
        "", "zero byte", "invalid UTF-8", "control byte", "unclosed block comment", "unclosed string",
        "wrong source stream or version", "invalid relative path", "length exceeds the transport",
        "path exceeds the transport", "empty source stream", "truncated source frame", "trailing data",
        "altered token mark", "input changed during transfer", "input read failed", "product write failed",
        "source cells did not return", "expected a .glean file or folder", "cannot read source directory",
        "the byte account does not balance"
    };
    if (out) fclose(out);
    report(code, why[code]);
    exit(1);
}
static void send_byte(int b) {
    if (staged == UINT64_MAX || fputc(b, out) == EOF) refuse(16);
    staged++;
}
static void finish(void) {
    source_scan s = {0};
    scan_state(&s, phase, depth, line, col, tailbytes, previous);
    scan_end(&s);
    int64_t error = s.fault[0];
    scan_end_back(&s);
    scan_state_back(&s, phase, depth, line, col, tailbytes, previous);
    if (memcmp(&s, &empty_scan, sizeof s)) refuse(17);
    if (error) refuse((int)error);
}
// Copy the recipient's continuation before returning both generated worlds.
static unsigned cell(int c, int a, int b) {
    source_scan s = {0};
    source_frame f = {0};
    scan_state(&s, phase, depth, line, col, tailbytes, previous);
    scan_cell(&s, c, a, b);
    int64_t p = s.phase[1], d = s.depth[1], l = s.row[1], x = s.column[1];
    int64_t n = s.tailbytes[1], prev = s.previous[1], k = s.kind[0], error = s.fault[0];
    source_product(&f, c, k);
    unsigned value = (unsigned)f.outgoing[0];
    source_product_back(&f, c, k);
    scan_cell_back(&s, c, a, b);
    scan_state_back(&s, phase, depth, line, col, tailbytes, previous);
    if (memcmp(&s, &empty_scan, sizeof s) || memcmp(&f, &empty_frame, sizeof f)) refuse(17);
    if (error) refuse((int)error);
    phase = p; depth = d; line = l; col = x; tailbytes = n; previous = prev;
    return value;
}
static void deliver(void) {
    unsigned v = cell(pending[0], waiting > 1 ? pending[1] : -1, waiting > 2 ? pending[2] : -1);
    if (restore && (int)(v >> 8) != marks[0]) refuse(13);
    send_byte(v & 255);
    if (!restore) send_byte(v >> 8);
    waiting--;
    memmove(pending, pending + 1, waiting * sizeof(int));
    memmove(marks, marks + 1, waiting * sizeof(int));
}

// Every byte is a possible split, including inside a length and between a byte
// and its mark. The file adapter keeps the continuation until the next call.
static void accept_byte(int c) {
    source_wire w = {0};
    source_byte(&w, field, left, prefixword, c, restore, members == 0);
    int64_t f = w.fieldout[0], l = w.leftout[0], p = w.prefixwordout[0];
    int b = (int)w.byteout[0], fault = (int)w.diagnostic[0];
    source_byte_back(&w, field, left, prefixword, c, restore, members == 0);
    if (memcmp(&w, &empty_wire, sizeof w)) refuse(17);
    if (fault) refuse(fault);
    if (c < 0) {
        if (!packing) finish();
        return;
    }
    if (crossed == UINT64_MAX) refuse(20);
    crossed++;
    if (unread) unread--;
    if (field == DATA) bytes++;
    if (packing) send_byte(c);
    else if (field == DATA || field == TAG) {
        if (field == DATA) pending[waiting] = b;
        else marks[waiting] = b;
        if (f != TAG && ++waiting == 3) deliver();
    } else send_byte(b);
    if (field == SIZEWORD && left == 1) { line = 1; col = 0; }
    if (f == PATHLEN && (field == DATA || field == TAG || field == SIZEWORD)) {
        while (waiting) deliver();
        // The language joins nonempty files with a newline. The separator is
        // virtual and belongs to neither the source nor the retained bytes.
        if (!packing && field != SIZEWORD && previous != 10) (void)cell(10, -1, -1);
        members++;
    }
    field = f; left = l; prefixword = p;
}
static void feed(const unsigned char *buf, size_t n) {
    reads_in++;
    unread = n;
    for (size_t i = 0; i < n; ++i) accept_byte(buf[i]);
}
static void word(uint64_t n) {
    for (int i = 0; i < 8; i++) accept_byte((unsigned char)(n >> (8 * i)));
}
static int64_t piece(int64_t path, int64_t size, int64_t pos, int64_t n, int last) {
    source_frame f = {0};
    source_piece(&f, path, size, pos, n, last);
    int64_t next = f.nextpos[0], error = f.statusword[0];
    source_piece_back(&f, path, size, pos, n, last);
    if (memcmp(&f, &empty_frame, sizeof f)) refuse(17);
    if (error) refuse(14);
    return next;
}
static void pack_file(const char *full, const char *relative) {
    int fd = open(full, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_size < 0) refuse(15);
    size_t path = strlen(relative);
    if (!path || path >= PAGE) refuse(9);
    word(path);
    for (size_t i = 0; i < path; i++) accept_byte((unsigned char)relative[i]);
    word(st.st_size);
    int64_t pos = 0;
    for (;;) {
        ssize_t n = read(fd, block, sizeof block);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) refuse(15);
        pos = piece(path, st.st_size, pos, n, !n);
        if (!n) break;
        feed(block, (size_t)n);
    }
    struct stat after;
    if (fstat(fd, &after) || after.st_size != st.st_size || after.st_mtime != st.st_mtime) refuse(14);
    if (close(fd)) refuse(15);
}
static void gather(const char *full, const char *relative, int level) {
    if (level > 64 || strlen(relative) >= PAGE) refuse(9);
    DIR *dir = opendir(full);
    if (!dir) refuse(19);
    List names = {0};
    errno = 0;
    for (struct dirent *e; (e = readdir(dir)); ) {
        if (e->d_name[0] != '.') push(&names, copy_of(e->d_name));
        errno = 0;
    }
    if (errno || closedir(dir)) refuse(19);
    sort(&names);
    for (size_t i = 0; i < names.n; i++) {
        char *name = names.v[i], *f = at_path(full, name);
        char *rel = *relative ? at_path(relative, name) : copy_of(name);
        struct stat st;
        if (lstat(f, &st)) refuse(15);
        if (S_ISDIR(st.st_mode)) gather(f, rel, level + 1);
        else if (ends(name, ".glean")) {
            if (!S_ISREG(st.st_mode)) refuse(15);
            pack_file(f, rel);
        }
        free(name); free(f); free(rel);
    }
    free(names.v);
}
static void pack(const char *path) {
    if (is_link(path)) refuse(18);
    for (const char *p = "GSF1"; *p; p++) accept_byte(*p);
    if (is_dir(path)) gather(path, "", 0);
    else if (is_file(path) && ends(path, ".glean"))
        pack_file(path, strrchr(path, '/') ? strrchr(path, '/') + 1 : path);
    else refuse(18);
    word(0);
}
int glean_source(int argc, char **argv) {
    packing = argc == 3 && !strcmp(argv[1], "--pack");
    restore = argc >= 2 && !strcmp(argv[1], "--restore");
    int framed = argc >= 2 && !strcmp(argv[1], "--frames");
    unsigned long width = PAGE;
    if ((restore || framed) && argc == 3) {
        char *end;
        width = strtoul(argv[2], &end, 10);
        if (*end || !width || width > PAGE) die("a source read takes 1 to 4096 bytes");
    } else if (!packing && argc != 2)
        die("glean --source [--pack] FILE|FOLDER, --frames [WIDTH] or --restore [WIDTH]");
    signal(SIGPIPE, SIG_IGN);
    out = tmpfile();
    if (!out) refuse(16);
    if (restore || framed) {
        for (;;) {
            ssize_t n = read(STDIN_FILENO, block, width);
            if (n < 0 && errno == EINTR) continue;
            if (n < 0) refuse(15);
            if (!n) break;
            feed(block, (size_t)n);
        }
    } else pack(argv[argc - 1]);
    accept_byte(-1);
    if (unread || waiting || (packing ? crossed != staged : restore ? crossed - bytes != staged : staged - bytes != crossed))
        refuse(20);
    if (fflush(out) || fseek(out, 0, SEEK_SET)) refuse(16);
    for (size_t n; (n = fread(block, 1, sizeof block, out)); ) {
        size_t pos = 0;
        while (pos < n) {
            ssize_t q = write(STDOUT_FILENO, block + pos, n - pos);
            if (q < 0 && errno == EINTR) continue;
            if (q <= 0) refuse(16);
            pos += (size_t)q;
            sent += (size_t)q;
        }
    }
    if (ferror(out) || sent != staged) refuse(16);
    int failed = fclose(out);
    out = NULL;
    if (failed) refuse(16);
    report(0, "returned");
    return 0;
}
