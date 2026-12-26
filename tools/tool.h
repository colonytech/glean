// tool.h: what the tools of this folder share, and c does not hand over: text that grows, a file read whole,
// a command run and heard, sha-256, json, patterns and the files a pattern finds. one header, and every tool is one file beside it.
#ifndef GLEAN_TOOL_H
#define GLEAN_TOOL_H
// posix as it stood in 2008, and no more: what is linked into glean has to find every name in the c library that lean carries
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE
#endif
#include <ctype.h>
#ifndef GLEAN_RUNTIME_ONLY
#include <dirent.h>
#endif
#include <errno.h>
#ifndef GLEAN_RUNTIME_ONLY
#include <fcntl.h>
#endif
#ifndef GLEAN_RUNTIME_ONLY
#include <fnmatch.h>
#endif
#include <limits.h>
#ifndef GLEAN_RUNTIME_ONLY
#include <poll.h>
#endif
#ifndef GLEAN_RUNTIME_ONLY
#include <signal.h>
#endif
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef GLEAN_RUNTIME_ONLY
#include <strings.h>
#endif
#ifndef GLEAN_RUNTIME_ONLY
#include <sys/stat.h>
#endif
#ifndef GLEAN_RUNTIME_ONLY
#include <sys/wait.h>
#endif
#ifndef GLEAN_FREESTANDING
#include <time.h>
#endif
#ifndef GLEAN_RUNTIME_ONLY
#include <unistd.h>
#endif

#define TOOL static __attribute__((unused))
#define ARGV(...) ((char *[]){__VA_ARGS__, NULL})

// ---------------------------------------------------------------- text

TOOL void die(const char *f, ...) {
    va_list a; va_start(a, f); fflush(stdout); vfprintf(stderr, f, a); va_end(a); fputc('\n', stderr); exit(1);
}
TOOL void *need(size_t n) { void *p = calloc(1, n ? n : 1); if (!p) die("out of memory"); return p; }
TOOL char *keep(const char *s, size_t n) { char *p = need(n + 1); memcpy(p, s, n); return p; }
TOOL char *copy_of(const char *s) { return keep(s, strlen(s)); }

typedef struct { char *s; size_t n, cap; } Buf;
TOOL void put(Buf *b, const void *s, size_t n) {
    if (b->n + n + 1 > b->cap) { b->cap = (b->n + n + 1) * 2; b->s = realloc(b->s, b->cap); if (!b->s) die("out of memory"); }
    if (n) memcpy(b->s + b->n, s, n);
    b->n += n; b->s[b->n] = 0;
}
#ifndef GLEAN_FREESTANDING
TOOL void add(Buf *b, const char *s) { put(b, s, strlen(s)); }
TOOL void addf(Buf *b, const char *f, ...) {
    va_list a, c; va_start(a, f); va_copy(c, a);
    int n = vsnprintf(NULL, 0, f, a); va_end(a);
    char *t = need((size_t)n + 1); vsnprintf(t, (size_t)n + 1, f, c); va_end(c);
    put(b, t, (size_t)n); free(t);
}
TOOL char *say(const char *f, ...) {
    va_list a, c; va_start(a, f); va_copy(c, a);
    int n = vsnprintf(NULL, 0, f, a); va_end(a);
    char *t = need((size_t)n + 1); vsnprintf(t, (size_t)n + 1, f, c); va_end(c);
    return t;
}

typedef struct { char **v; size_t n, cap; } List;
TOOL void push(List *l, char *s) {
    if (l->n == l->cap) { l->cap = l->cap ? l->cap * 2 : 16; l->v = realloc(l->v, l->cap * sizeof *l->v); if (!l->v) die("out of memory"); }
    l->v[l->n++] = s;
}
TOOL int has(const List *l, const char *s) { for (size_t i = 0; i < l->n; i++) if (!strcmp(l->v[i], s)) return 1; return 0; }
TOOL int by_name(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
TOOL void sort(List *l) { if (l->n) qsort(l->v, l->n, sizeof *l->v, by_name); }
TOOL char *join(const List *l, const char *sep) {
    Buf b = {0}; put(&b, "", 0);
    for (size_t i = 0; i < l->n; i++) { if (i) add(&b, sep); add(&b, l->v[i]); }
    return b.s;
}
TOOL int starts(const char *s, const char *p) { return !strncmp(s, p, strlen(p)); }
TOOL int ends(const char *s, const char *p) { size_t a = strlen(s), b = strlen(p); return a >= b && !strcmp(s + a - b, p); }
TOOL size_t count(const char *s, const char *a) { size_t n = 0, k = strlen(a); if (!k) return 0; for (const char *p = s; (p = strstr(p, a)); p += k) n++; return n; }
TOOL char *replaced(const char *s, const char *a, const char *b) {
    Buf o = {0}; put(&o, "", 0); size_t k = strlen(a);
    for (const char *p; k && (p = strstr(s, a)); s = p + k) { put(&o, s, (size_t)(p - s)); add(&o, b); }
    add(&o, s); return o.s;
}
// the lines of a text, as they are without their ends
TOOL List lines(const char *t) {
    List l = {0};
    while (*t) {
        size_t n = strcspn(t, "\r\n"); push(&l, keep(t, n)); t += n;
        if (t[0] == '\r' && t[1] == '\n') t += 2; else if (*t) t++;
    }
    return l;
}
TOOL char *strip(const char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s); while (n && isspace((unsigned char)s[n - 1])) n--;
    return keep(s, n);
}
// a text is counted and cut by its characters, and a character of utf-8 is one or more bytes
TOOL size_t points(const char *s) { size_t n = 0; for (; *s; s++) n += ((unsigned char)*s & 0xC0) != 0x80; return n; }
TOOL char *head(const char *s, size_t most) {
    const char *p = s;
    for (size_t n = 0; *p; p++) if (((unsigned char)*p & 0xC0) != 0x80 && n++ == most) break;
    return keep(s, (size_t)(p - s));
}
TOOL char *commas(long long x) {
    char raw[32], out[48]; snprintf(raw, sizeof raw, "%lld", x < 0 ? -x : x);
    size_t n = strlen(raw), j = 0; if (x < 0) out[j++] = '-';
    for (size_t i = 0; i < n; i++) { if (i && (n - i) % 3 == 0) out[j++] = ','; out[j++] = raw[i]; }
    out[j] = 0; return copy_of(out);
}
TOOL int by_size(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
TOOL double median(const double *v, size_t n) { double *c = need(n * sizeof *c); memcpy(c, v, n * sizeof *c); qsort(c, n, sizeof *c, by_size); double m = n % 2 ? c[n / 2] : (c[n / 2 - 1] + c[n / 2]) / 2; free(c); return m; }
// a number as it is written down: to so many places, the noughts at its end left off but for one
TOOL char *number(double x, int places) { char *s = say("%.*f", places, x); size_t n = strlen(s); while (n > 1 && s[n - 1] == '0' && s[n - 2] != '.') s[--n] = 0; return s; }
TOOL void numbers(Buf *b, const double *v, size_t n, int places) { add(b, "["); for (size_t i = 0; i < n; i++) { if (i) add(b, ", "); add(b, number(v[i], places)); } add(b, "]"); }
#ifndef GLEAN_RUNTIME_ONLY
TOOL double now_ms(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6; }
#endif

// ---------------------------------------------------------------- files

TOOL char *slurp(const char *path, size_t *n) {
    FILE *f = fopen(path, "rb"); if (!f) return NULL;
    Buf b = {0}; put(&b, "", 0); char part[65536]; size_t k;
    while ((k = fread(part, 1, sizeof part, f)) > 0) put(&b, part, k);
    int bad = ferror(f); fclose(f); if (bad) { free(b.s); return NULL; }
    if (n) *n = b.n;
    return b.s;
}
TOOL void spit(const char *path, const void *data, size_t n) {
    FILE *f = fopen(path, "wb");
    if (!f || fwrite(data, 1, n, f) != n || fclose(f)) die("%s cannot be written: %s", path, strerror(errno));
}
TOOL void spit_text(const char *path, const char *text) { spit(path, text, strlen(text)); }
#ifndef GLEAN_RUNTIME_ONLY
TOOL int is_file(const char *p) { struct stat st; return !stat(p, &st) && S_ISREG(st.st_mode); }
TOOL int is_dir(const char *p) { struct stat st; return !stat(p, &st) && S_ISDIR(st.st_mode); }
TOOL int is_link(const char *p) { struct stat st; return !lstat(p, &st) && S_ISLNK(st.st_mode); }
TOOL int is_there(const char *p) { struct stat st; return !lstat(p, &st); }
TOOL long long size_of(const char *p) { struct stat st; return stat(p, &st) ? -1 : (long long)st.st_size; }
TOOL char *at_path(const char *a, const char *b) { return say("%s/%s", a, b); }
TOOL char *real(const char *p) { char *r = realpath(p, NULL); if (!r) die("%s: %s", p, strerror(errno)); return r; }
TOOL void mkdirs(const char *path) {
    char *p = copy_of(path);
    for (char *q = p + 1; ; q++) {
        if (*q == '/' || !*q) { char c = *q; *q = 0; if (mkdir(p, 0777) && errno != EEXIST) die("%s: %s", p, strerror(errno)); *q = c; if (!c) break; }
    }
    free(p);
}
TOOL List listdir(const char *path) {
    List l = {0}; DIR *d = opendir(path); if (!d) return l;
    for (struct dirent *e; (e = readdir(d)); ) if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) push(&l, copy_of(e->d_name));
    closedir(d); sort(&l); return l;
}
TOOL void rmtree(const char *path) {
    struct stat st; if (lstat(path, &st)) return;
    if (S_ISDIR(st.st_mode)) { List l = listdir(path); for (size_t i = 0; i < l.n; i++) rmtree(at_path(path, l.v[i])); rmdir(path); }
    else unlink(path);
}
TOOL char *tempdir(const char *under) {
    char *t = say("%s/tmpXXXXXX", under); if (!mkdtemp(t)) die("%s: %s", t, strerror(errno));
    return real(t);
}
TOOL void copy_file(const char *src, const char *dst) {
    size_t n; char *data = slurp(src, &n); if (!data) die("%s cannot be read", src);
    struct stat st; stat(src, &st); spit(dst, data, n); chmod(dst, st.st_mode & 0777); free(data);
}
TOOL void relink(const char *target, const char *path) {
    if (is_link(path)) unlink(path);
    if (symlink(target, path)) die("%s -> %s: %s", path, target, strerror(errno));
}
// a tree copied as it is, a link staying a link
TOOL void copy_tree(const char *src, const char *dst) {
    struct stat st; if (lstat(src, &st)) die("%s: %s", src, strerror(errno));
    if (S_ISLNK(st.st_mode)) { char to[PATH_MAX]; ssize_t n = readlink(src, to, sizeof to - 1); if (n < 0) die("%s: %s", src, strerror(errno)); to[n] = 0; if (symlink(to, dst)) die("%s: %s", dst, strerror(errno)); }
    else if (S_ISDIR(st.st_mode)) { mkdirs(dst); List l = listdir(src); for (size_t i = 0; i < l.n; i++) copy_tree(at_path(src, l.v[i]), at_path(dst, l.v[i])); }
    else copy_file(src, dst);
}
// a program is a .glean file, or a folder: what stands in it in the order of the names, of a file whose name ends in .glean its text
// and of a folder what stands in that folder. a name that begins with a full stop is passed over
TOOL int program_under(const char *path, int deep) {
    struct stat st; if (stat(path, &st)) return 0;
    if (!S_ISDIR(st.st_mode)) return S_ISREG(st.st_mode) && ends(path, ".glean");
    if (deep > 64) return 0;
    List l = listdir(path);
    for (size_t i = 0; i < l.n; i++) if (l.v[i][0] != '.' && program_under(at_path(path, l.v[i]), deep + 1)) return 1;
    return 0;
}
TOOL int is_program(const char *path) { return program_under(path, 0); }
TOOL int program_reads(Buf *b, const char *path, int deep) {
    List l = listdir(path);
    for (size_t i = 0; i < l.n; i++) {
        if (l.v[i][0] == '.') continue;
        char *p = at_path(path, l.v[i]);
        if (is_dir(p)) { if (deep >= 64 || !program_reads(b, p, deep + 1)) return 0; }
        else if (ends(l.v[i], ".glean")) { char *t = slurp(p, NULL); if (!t) return 0; add(b, t); if (b->n && b->s[b->n - 1] != '\n') add(b, "\n"); }
    }
    return 1;
}
TOOL char *program_text(const char *path) {
    if (!is_dir(path)) return slurp(path, NULL);
    Buf b = {0}; put(&b, "", 0);
    return program_reads(&b, path, 0) ? b.s : NULL;
}

// the files a pattern finds under a root: * ? [] within a name, and ** for any folders between. a name that begins with a dot is found only by a pattern that does
static void found_all(const char *dir, const char *shown, List *out) {      // everything under a folder, names that begin with a dot left out
    List l = listdir(dir);
    for (size_t i = 0; i < l.n; i++) {
        if (l.v[i][0] == '.') continue;
        char *full = at_path(dir, l.v[i]), *rel = *shown ? at_path(shown, l.v[i]) : copy_of(l.v[i]);
        push(out, rel);
        if (is_dir(full)) found_all(full, rel, out);
    }
}
static void found_in(const char *dir, const char *shown, char **part, size_t parts, List *out) {
    if (!parts) return;
    const char *p = part[0]; int last = parts == 1;
    if (!strcmp(p, "**")) {
        if (last) { push(out, *shown ? say("%s/", shown) : copy_of("")); found_all(dir, shown, out); return; }
        found_in(dir, shown, part + 1, parts - 1, out);
        List l = listdir(dir);
        for (size_t i = 0; i < l.n; i++) {
            if (l.v[i][0] == '.') continue;
            char *full = at_path(dir, l.v[i]), *rel = *shown ? at_path(shown, l.v[i]) : copy_of(l.v[i]);
            if (is_dir(full)) found_in(full, rel, part, parts, out);
        }
        return;
    }
    if (!strpbrk(p, "*?[")) {
        char *full = at_path(dir, p), *rel = *shown ? at_path(shown, p) : copy_of(p);
        if (last) { if (is_there(full)) push(out, rel); } else if (is_dir(full)) found_in(full, rel, part + 1, parts - 1, out);
        return;
    }
    List l = listdir(dir);
    for (size_t i = 0; i < l.n; i++) {
        if (l.v[i][0] == '.' && p[0] != '.') continue;
        if (fnmatch(p, l.v[i], 0)) continue;
        char *full = at_path(dir, l.v[i]), *rel = *shown ? at_path(shown, l.v[i]) : copy_of(l.v[i]);
        if (last) push(out, rel); else if (is_dir(full)) found_in(full, rel, part + 1, parts - 1, out);
    }
}
TOOL List found(const char *root, const char *pattern) {
    List part = {0}, all = {0}, out = {0}; char *p = copy_of(pattern); int folders = ends(pattern, "/");
    for (char *q = strtok(p, "/"); q; q = strtok(NULL, "/")) push(&part, q);
    found_in(root, "", part.v, part.n, &all);
    for (size_t i = 0; i < all.n; i++) {
        if (!folders) push(&out, all.v[i]);
        else if (*all.v[i] && !ends(all.v[i], "/") && is_dir(at_path(root, all.v[i]))) push(&out, say("%s/", all.v[i]));
    }
    sort(&out);
    return out;
}

// ---------------------------------------------------------------- a command run and heard

typedef struct { int code; char *out; size_t out_n; char *err; size_t err_n; } Ran;
// where it runs, what it is handed, what its world is given ("K=V") or loses ("K"), how long it may take, whether both its voices are one,
// and whether it is given no world at all
typedef struct { const char *cwd; const char *input; size_t input_n; const char **env; int seconds; int merged; int bare; } How;
extern char **environ;

TOOL Ran run(char *const argv[], How how) {
    int in[2] = {-1, -1}, out[2], err[2];
    if (how.input && !how.input_n) how.input_n = strlen(how.input);
    if (pipe(out) || pipe(err) || (how.input && pipe(in))) die("pipe: %s", strerror(errno));
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) die("fork: %s", strerror(errno));
    if (!pid) {
        if (how.cwd && chdir(how.cwd)) { fprintf(stderr, "%s: %s\n", how.cwd, strerror(errno)); _exit(127); }
        if (how.bare) { static char *none[] = {NULL}; environ = none; }
        for (const char **e = how.env; e && *e; e++) {
            const char *eq = strchr(*e, '=');
            if (eq) setenv(keep(*e, (size_t)(eq - *e)), eq + 1, 1); else unsetenv(*e);
        }
        if (how.input) dup2(in[0], 0); else { int z = open("/dev/null", O_RDONLY); dup2(z, 0); close(z); }
        dup2(out[1], 1); dup2(how.merged ? out[1] : err[1], 2);
        close(out[0]); close(out[1]); close(err[0]); close(err[1]); if (how.input) { close(in[0]); close(in[1]); }
        execvp(argv[0], argv);
        fprintf(stderr, "%s: %s\n", argv[0], strerror(errno)); _exit(127);
    }
    close(out[1]); close(err[1]); if (how.input) close(in[0]);
    signal(SIGPIPE, SIG_IGN);
    Buf o = {0}, e = {0}; put(&o, "", 0); put(&e, "", 0);
    size_t sent = 0; int open_out = 1, open_err = 1, open_in = how.input != NULL, late = 0;
    if (open_in && !how.input_n) { close(in[1]); open_in = 0; }
    time_t until = how.seconds ? time(NULL) + how.seconds : 0;
    char part[65536];
    while (open_out || open_err) {
        struct pollfd p[3]; int n = 0, io = -1, ie = -1, ii = -1, wait = -1;
        if (open_out) { p[n] = (struct pollfd){out[0], POLLIN, 0}; io = n++; }
        if (open_err) { p[n] = (struct pollfd){err[0], POLLIN, 0}; ie = n++; }
        if (open_in) { p[n] = (struct pollfd){in[1], POLLOUT, 0}; ii = n++; }
        if (until) { long left = (long)(until - time(NULL)); if (left <= 0) { kill(pid, SIGKILL); late = 1; break; } wait = (int)left * 1000; }
        if (poll(p, (nfds_t)n, wait) < 0) { if (errno == EINTR) continue; die("poll: %s", strerror(errno)); }
        if (io >= 0 && p[io].revents) { ssize_t k = read(out[0], part, sizeof part); if (k > 0) put(&o, part, (size_t)k); else if (k == 0 || errno != EINTR) { close(out[0]); open_out = 0; } }
        if (ie >= 0 && p[ie].revents) { ssize_t k = read(err[0], part, sizeof part); if (k > 0) put(&e, part, (size_t)k); else if (k == 0 || errno != EINTR) { close(err[0]); open_err = 0; } }
        if (ii >= 0 && p[ii].revents) {
            ssize_t k = write(in[1], how.input + sent, how.input_n - sent);
            if (k > 0) sent += (size_t)k;
            if ((k < 0 && errno != EINTR && errno != EAGAIN) || sent == how.input_n) { close(in[1]); open_in = 0; }
        }
    }
    if (open_in) close(in[1]);
    if (open_out) close(out[0]);
    if (open_err) close(err[0]);
    int st = 0; while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    return (Ran){ late ? 124 : WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st), o.s, o.n, e.s, e.n };
}
// what a command says when it is asked and comes back with 0, without the space at its ends
TOOL char *asked(char *const argv[], const char *cwd) {
    Ran r = run(argv, (How){.cwd = cwd});
    if (r.code) die("%s came back with %d: %s", argv[0], r.code, r.err);
    return strip(r.out);
}

#endif

// ---------------------------------------------------------------- sha-256

TOOL void sha256(const void *data, size_t n, unsigned char out[32]) {
    static const uint32_t K[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
    uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    const unsigned char *p = data; unsigned char block[128]; size_t whole = n / 64 * 64, rest = n - whole;
    memset(block, 0, sizeof block); memcpy(block, p + whole, rest); block[rest] = 0x80;
    size_t tail = rest < 56 ? 64 : 128; uint64_t bits = (uint64_t)n * 8;
    for (int i = 0; i < 8; i++) block[tail - 1 - i] = (unsigned char)(bits >> (8 * i));
    for (size_t at = 0; at < whole + tail; at += 64) {
        const unsigned char *b = at < whole ? p + at : block + (at - whole);
        uint32_t w[64], a[8];
        for (int i = 0; i < 16; i++) w[i] = (uint32_t)b[4 * i] << 24 | (uint32_t)b[4 * i + 1] << 16 | (uint32_t)b[4 * i + 2] << 8 | b[4 * i + 3];
#define ROR(x, k) ((x) >> (k) | (x) << (32 - (k)))
        for (int i = 16; i < 64; i++) w[i] = w[i - 16] + (ROR(w[i - 15], 7) ^ ROR(w[i - 15], 18) ^ w[i - 15] >> 3) + w[i - 7] + (ROR(w[i - 2], 17) ^ ROR(w[i - 2], 19) ^ w[i - 2] >> 10);
        memcpy(a, h, sizeof a);
        for (int i = 0; i < 64; i++) {
            uint32_t t1 = a[7] + (ROR(a[4], 6) ^ ROR(a[4], 11) ^ ROR(a[4], 25)) + ((a[4] & a[5]) ^ (~a[4] & a[6])) + K[i] + w[i];
            uint32_t t2 = (ROR(a[0], 2) ^ ROR(a[0], 13) ^ ROR(a[0], 22)) + ((a[0] & a[1]) ^ (a[0] & a[2]) ^ (a[1] & a[2]));
            a[7] = a[6]; a[6] = a[5]; a[5] = a[4]; a[4] = a[3] + t1; a[3] = a[2]; a[2] = a[1]; a[1] = a[0]; a[0] = t1 + t2;
        }
#undef ROR
        for (int i = 0; i < 8; i++) h[i] += a[i];
    }
    for (int i = 0; i < 8; i++) for (int j = 0; j < 4; j++) out[4 * i + j] = (unsigned char)(h[i] >> (24 - 8 * j));
}
TOOL char *sha_of(const void *data, size_t n) {
    unsigned char d[32]; sha256(data, n, d); char *s = need(65);
    for (int i = 0; i < 32; i++) snprintf(s + 2 * i, 3, "%02x", d[i]);
    return s;
}
TOOL char *sha_file(const char *path) { size_t n; char *data = slurp(path, &n); if (!data) return NULL; char *s = sha_of(data, n); free(data); return s; }

#endif

// ---------------------------------------------------------------- json

enum { J_NULL, J_FALSE, J_TRUE, J_NUM, J_STR, J_ARR, J_OBJ };
typedef struct J J;
struct J { int k; double num; long long i; int whole; char *s; J **v; char **key; size_t len; };
typedef struct { const char *p; const char *why; int depth; } JRead;

static void j_space(JRead *r) { while (*r->p == ' ' || *r->p == '\t' || *r->p == '\n' || *r->p == '\r') r->p++; }
static void utf8_put(Buf *b, unsigned long c) {
    char o[4]; size_t n;
    if (c < 0x80) { o[0] = (char)c; n = 1; }
    else if (c < 0x800) { o[0] = (char)(0xC0 | c >> 6); o[1] = (char)(0x80 | (c & 63)); n = 2; }
    else if (c < 0x10000) { o[0] = (char)(0xE0 | c >> 12); o[1] = (char)(0x80 | (c >> 6 & 63)); o[2] = (char)(0x80 | (c & 63)); n = 3; }
    else { o[0] = (char)(0xF0 | c >> 18); o[1] = (char)(0x80 | (c >> 12 & 63)); o[2] = (char)(0x80 | (c >> 6 & 63)); o[3] = (char)(0x80 | (c & 63)); n = 4; }
    put(b, o, n);
}
static int j_hex4(const char *p, unsigned long *c) {
    *c = 0;
    for (int i = 0; i < 4; i++) { if (!isxdigit((unsigned char)p[i])) return 0; *c = *c * 16 + (unsigned long)(isdigit((unsigned char)p[i]) ? p[i] - '0' : tolower((unsigned char)p[i]) - 'a' + 10); }
    return 1;
}
static char *j_string(JRead *r) {
    Buf b = {0}; put(&b, "", 0); r->p++;
    for (;;) {
        unsigned char c = (unsigned char)*r->p;
        if (!c || c < 0x20) { r->why = "a string is not closed"; return NULL; }
        if (c == '"') { r->p++; return b.s; }
        if (c != '\\') { put(&b, r->p++, 1); continue; }
        char e = r->p[1]; r->p += 2;
        if (e == 'u') {
            unsigned long u, low;
            if (!j_hex4(r->p, &u)) { r->why = "a \\u is not four hex digits"; return NULL; }
            r->p += 4;
            if (u >= 0xD800 && u < 0xDC00 && r->p[0] == '\\' && r->p[1] == 'u' && j_hex4(r->p + 2, &low) && low >= 0xDC00 && low < 0xE000) { u = 0x10000 + ((u - 0xD800) << 10) + (low - 0xDC00); r->p += 6; }
            utf8_put(&b, u);
        } else {
            const char *from = "\"\\/bfnrt", *to = "\"\\/\b\f\n\r\t", *at = e ? strchr(from, e) : NULL;
            if (!at) { r->why = "a string has an escape that json does not have"; return NULL; }
            put(&b, to + (at - from), 1);
        }
    }
}
static J *j_value(JRead *r) {
    j_space(r);
    J *j = need(sizeof *j); char c = *r->p;
    if (++r->depth > 512) { r->why = "too deep"; return NULL; }
    if (c == '{' || c == '[') {
        char close = c == '{' ? '}' : ']'; j->k = c == '{' ? J_OBJ : J_ARR; r->p++; j_space(r);
        size_t cap = 0;
        if (*r->p == close) r->p++;
        else for (;;) {
            char *key = NULL;
            if (j->k == J_OBJ) {
                j_space(r); if (*r->p != '"') { r->why = "a member has no name"; return NULL; }
                if (!(key = j_string(r))) return NULL;
                j_space(r); if (*r->p++ != ':') { r->why = "a name has no colon after it"; return NULL; }
            }
            J *v = j_value(r); if (!v) return NULL;
            if (j->len == cap) { cap = cap ? cap * 2 : 8; j->v = realloc(j->v, cap * sizeof *j->v); j->key = realloc(j->key, cap * sizeof *j->key); if (!j->v || !j->key) die("out of memory"); }
            j->v[j->len] = v; j->key[j->len++] = key;
            j_space(r);
            if (*r->p == ',') { r->p++; continue; }
            if (*r->p == close) { r->p++; break; }
            r->why = "a list or an object is not closed"; return NULL;
        }
    } else if (c == '"') { j->k = J_STR; if (!(j->s = j_string(r))) return NULL; }
    else if (!strncmp(r->p, "true", 4)) { j->k = J_TRUE; r->p += 4; }
    else if (!strncmp(r->p, "false", 5)) { j->k = J_FALSE; r->p += 5; }
    else if (!strncmp(r->p, "null", 4)) { j->k = J_NULL; r->p += 4; }
    else if (c == '-' || isdigit((unsigned char)c)) {
        const char *q = r->p; if (*q == '-') q++;
        if (!isdigit((unsigned char)*q)) { r->why = "a number has no digits"; return NULL; }
        while (isdigit((unsigned char)*q)) q++;
        j->whole = 1;
        if (*q == '.') { j->whole = 0; q++; while (isdigit((unsigned char)*q)) q++; }
        if (*q == 'e' || *q == 'E') { j->whole = 0; q++; if (*q == '+' || *q == '-') q++; while (isdigit((unsigned char)*q)) q++; }
        char *text = keep(r->p, (size_t)(q - r->p)); j->k = J_NUM; j->num = strtod(text, NULL); j->i = j->whole ? strtoll(text, NULL, 10) : (long long)j->num; free(text); r->p = q;
    } else { r->why = *r->p ? "this is not json" : "the json ends early"; return NULL; }
    r->depth--;
    return j;
}
// a text read as json, or nothing and the reason
TOOL J *json(const char *text, const char **why) {
    JRead r = {text, NULL, 0}; J *j = j_value(&r);
    if (j) { j_space(&r); if (*r.p) { r.why = "there is more after the json"; j = NULL; } }
    if (why) *why = r.why;
    return j;
}
TOOL int is(const J *j, int k) { return j && j->k == k; }
TOOL J *at(const J *o, const char *key) {
    if (!is(o, J_OBJ)) return NULL;
    J *got = NULL; for (size_t i = 0; i < o->len; i++) if (!strcmp(o->key[i], key)) got = o->v[i];
    return got;
}
TOOL const char *str(const J *j) { return is(j, J_STR) ? j->s : NULL; }
TOOL int is_whole(const J *j) { return is(j, J_NUM) && j->whole; }
#ifndef GLEAN_FREESTANDING
// a string as json writes it with nothing but ascii, the way python's json.dumps does
TOOL void json_string(Buf *b, const char *s) {
    add(b, "\"");
    for (const unsigned char *p = (const unsigned char *)s; *p; ) {
        unsigned long c = *p; int more = c < 0x80 ? 0 : c >> 5 == 6 ? 1 : c >> 4 == 14 ? 2 : c >> 3 == 30 ? 3 : -1;
        if (more > 0) { c &= 0xFFu >> (more + 2); for (int i = 1; i <= more; i++) { if ((p[i] & 0xC0) != 0x80) { more = -1; break; } c = c << 6 | (p[i] & 63); } }
        if (more < 0) { c = 0xFFFD; more = 0; }
        p += more + 1;
        if (c == '"') add(b, "\\\""); else if (c == '\\') add(b, "\\\\"); else if (c == '\n') add(b, "\\n"); else if (c == '\r') add(b, "\\r");
        else if (c == '\t') add(b, "\\t"); else if (c == '\b') add(b, "\\b"); else if (c == '\f') add(b, "\\f");
        else if (c < 0x20 || (c >= 0x80 && c < 0x10000)) addf(b, "\\u%04lx", c);
        else if (c >= 0x10000) { c -= 0x10000; addf(b, "\\u%04lx\\u%04lx", 0xD800 + (c >> 10), 0xDC00 + (c & 0x3FF)); }
        else { char one = (char)c; put(b, &one, 1); }
    }
    add(b, "\"");
}
// a value written on one line, the way json.dumps writes it
TOOL void json_out(Buf *b, const J *j) {
    if (!j || j->k == J_NULL) add(b, "null");
    else if (j->k == J_TRUE) add(b, "true"); else if (j->k == J_FALSE) add(b, "false");
    else if (j->k == J_NUM) { if (j->whole) addf(b, "%lld", j->i); else addf(b, "%.17g", j->num); }
    else if (j->k == J_STR) json_string(b, j->s);
    else {
        add(b, j->k == J_OBJ ? "{" : "[");
        for (size_t i = 0; i < j->len; i++) { if (i) add(b, ", "); if (j->k == J_OBJ) { json_string(b, j->key[i]); add(b, ": "); } json_out(b, j->v[i]); }
        add(b, j->k == J_OBJ ? "}" : "]");
    }
}

// ---------------------------------------------------------------- patterns
// a pattern is read over bytes. it has letters, . [] \d \w \s \b and their opposites, ( ) (?: ) | * + ? {n,m}, each of the last four lazy with a ? after it, and ^ $.
// it has no names, no looking ahead or behind and nothing that refers back, and a pattern that asks for those is not read.

enum { R_CHAR, R_ANY, R_SET, R_SPLIT, R_JMP, R_BOL, R_EOL, R_WORD, R_NOWORD, R_MATCH };
typedef struct { int op, x, y; } RInst;
typedef struct { RInst *code; int n, cap; unsigned char (*set)[32]; int sets; int lines; const char *why; const char *p; } Re;

static int r_emit(Re *re, int op, int x, int y) {
    if (re->n == re->cap) { re->cap = re->cap ? re->cap * 2 : 64; re->code = realloc(re->code, (size_t)re->cap * sizeof *re->code); if (!re->code) die("out of memory"); }
    re->code[re->n] = (RInst){op, x, y}; return re->n++;
}
static int r_set(Re *re) { re->set = realloc(re->set, (size_t)(re->sets + 1) * 32); if (!re->set) die("out of memory"); memset(re->set[re->sets], 0, 32); return re->sets++; }
static void r_bit(unsigned char *s, int c) { s[c >> 3] |= (unsigned char)(1 << (c & 7)); }
static void r_class(unsigned char *s, char k) {
    for (int c = 0; c < 256; c++) {
        int in = k == 'd' ? isdigit(c) && c < 128 : k == 'w' ? (c < 128 && (isalnum(c) || c == '_')) : (c == ' ' || (c >= 9 && c <= 13));
        if (in) r_bit(s, c);
    }
}
static int r_escape(Re *re, int *c) {   // 1: a byte in *c. 2: a class letter in *c. 0: not read
    char e = *re->p; if (!e) { re->why = "a pattern ends in a backslash"; return 0; }
    re->p++;
    if (strchr("dDwWsS", e)) { *c = e; return 2; }
    if (e == 'n') *c = '\n'; else if (e == 't') *c = '\t'; else if (e == 'r') *c = '\r'; else if (e == 'f') *c = '\f'; else if (e == 'v') *c = '\v';
    else if (e == 'x' && isxdigit((unsigned char)re->p[0]) && isxdigit((unsigned char)re->p[1])) { char h[3] = {re->p[0], re->p[1], 0}; *c = (int)strtol(h, NULL, 16); re->p += 2; }
    else if (isalnum((unsigned char)e)) { re->why = "a pattern has an escape that is not read here"; return 0; }
    else *c = (unsigned char)e;
    return 1;
}
static int r_alt(Re *re, int depth);
static int r_atom(Re *re, int depth) {
    char c = *re->p++;
    if (c == '(') {
        if (re->p[0] == '?') { if (re->p[1] != ':') { re->why = "a pattern looks around or names a group, and that is not read here"; return 0; } re->p += 2; }
        if (!r_alt(re, depth + 1)) return 0;
        if (*re->p++ != ')') { re->why = "a group is not closed"; return 0; }
    } else if (c == '[') {
        int s = r_set(re), not = 0; unsigned char *set;
        if (*re->p == '^') { not = 1; re->p++; }
        for (int first = 1; ; first = 0) {
            int a = (unsigned char)*re->p; set = re->set[s];
            if (!a) { re->why = "a set is not closed"; return 0; }
            if (a == ']' && !first) { re->p++; break; }
            re->p++;
            if (a == '\\') { int k = r_escape(re, &a); if (!k) return 0; if (k == 2) { unsigned char t[32] = {0}; r_class(t, (char)tolower(a)); for (int i = 0; i < 32; i++) set[i] |= isupper(a) ? (unsigned char)~t[i] : t[i]; continue; } }
            int b = a;
            if (re->p[0] == '-' && re->p[1] && re->p[1] != ']') {
                re->p++; b = (unsigned char)*re->p++;
                if (b == '\\') { int k = r_escape(re, &b); if (k != 1) { re->why = "a range ends in a class"; return 0; } }
                if (b < a) { re->why = "a range runs backwards"; return 0; }
            }
            for (int x = a; x <= b; x++) r_bit(set, x);
        }
        if (not) for (int i = 0; i < 32; i++) set[i] = (unsigned char)~set[i];
        r_emit(re, R_SET, s, 0);
    } else if (c == '.') r_emit(re, R_ANY, 0, 0);
    else if (c == '^') r_emit(re, R_BOL, 0, 0);
    else if (c == '$') r_emit(re, R_EOL, 0, 0);
    else if (c == '\\') {
        if (*re->p == 'b') { re->p++; r_emit(re, R_WORD, 0, 0); }
        else if (*re->p == 'B') { re->p++; r_emit(re, R_NOWORD, 0, 0); }
        else {
            int a, k = r_escape(re, &a); if (!k) return 0;
            if (k == 2) { int s = r_set(re); unsigned char t[32] = {0}; r_class(t, (char)tolower(a)); for (int i = 0; i < 32; i++) re->set[s][i] = isupper(a) ? (unsigned char)~t[i] : t[i]; r_emit(re, R_SET, s, 0); }
            else r_emit(re, R_CHAR, a, 0);
        }
    } else if (c == '*' || c == '+' || c == '?') { re->why = "a pattern repeats nothing"; return 0; }
    else r_emit(re, R_CHAR, (unsigned char)c, 0);
    return 1;
}
// one copy of the code from..to laid at the end, with its jumps moved along
static void r_again(Re *re, int from, int to) {
    int by = re->n - from;
    for (int i = from; i < to; i++) { RInst in = re->code[i]; if (in.op == R_SPLIT) { in.x += by; in.y += by; } else if (in.op == R_JMP) in.x += by; r_emit(re, in.op, in.x, in.y); }
}
static void r_insert(Re *re, int where, int op) {
    r_emit(re, 0, 0, 0);
    memmove(re->code + where + 1, re->code + where, (size_t)(re->n - 1 - where) * sizeof *re->code);
    for (int i = where + 1; i < re->n; i++) { RInst *in = &re->code[i]; if (in->op == R_SPLIT) { if (in->x >= where) in->x++; if (in->y >= where) in->y++; } else if (in->op == R_JMP && in->x >= where) in->x++; }
    re->code[where] = (RInst){op, 0, 0};
}
static int r_rep(Re *re, int depth) {
    int from = re->n;
    if (!r_atom(re, depth)) return 0;
    for (;;) {
        int min, max; char c = *re->p;
        if (c == '*') { min = 0; max = -1; re->p++; } else if (c == '+') { min = 1; max = -1; re->p++; } else if (c == '?') { min = 0; max = 1; re->p++; }
        else if (c == '{' && (isdigit((unsigned char)re->p[1]) || re->p[1] == ',')) {
            const char *q = re->p + 1; char *e = (char *)q; min = 0;
            if (isdigit((unsigned char)*q)) min = (int)strtol(q, &e, 10);
            max = min;
            if (*e == ',') { e++; if (*e == '}') max = -1; else if (isdigit((unsigned char)*e)) max = (int)strtol(e, &e, 10); else break; }
            else if (e == q) break;
            if (*e != '}') break;
            if (min > 1000 || max > 1000 || (max >= 0 && max < min)) { re->why = "a pattern counts further than is read here"; return 0; }
            re->p = e + 1;
        } else break;
        int lazy = *re->p == '?'; if (lazy) re->p++;
        int to = re->n, len = to - from;
        if (len > 4096 && (min > 1 || max > 1)) { re->why = "a pattern repeats too much"; return 0; }
        // the first copy stands. min - 1 more are laid after it, and then what may still come
        if (min == 0) {                                   // (x)* or (x)? or (x){0,m}: a way round the first copy
            r_insert(re, from, R_SPLIT); to++;
            if (max < 0) { r_emit(re, R_JMP, from, 0); re->code[from] = (RInst){R_SPLIT, lazy ? re->n : from + 1, lazy ? from + 1 : re->n}; }
            else {
                int *hole = need(sizeof *hole * (size_t)(max + 1)), h = 0; hole[h++] = from;
                for (int k = 1; k < max; k++) { int s = r_emit(re, R_SPLIT, 0, 0); hole[h++] = s; r_again(re, from + 1, to); }
                for (int k = 0; k < h; k++) re->code[hole[k]] = (RInst){R_SPLIT, lazy ? re->n : hole[k] + 1, lazy ? hole[k] + 1 : re->n};
                free(hole);
            }
        } else {
            for (int k = 1; k < min; k++) r_again(re, from, to);
            if (max < 0) { int last = re->n - len; int s = r_emit(re, R_SPLIT, 0, 0); re->code[s] = (RInst){R_SPLIT, lazy ? s + 1 : last, lazy ? last : s + 1}; }
            else {
                int *hole = need(sizeof *hole * (size_t)(max - min + 1)), h = 0;
                for (int k = min; k < max; k++) { int s = r_emit(re, R_SPLIT, 0, 0); hole[h++] = s; r_again(re, from, to); }
                for (int k = 0; k < h; k++) re->code[hole[k]] = (RInst){R_SPLIT, lazy ? re->n : hole[k] + 1, lazy ? hole[k] + 1 : re->n};
                free(hole);
            }
        }
        if (re->n > 200000) { re->why = "a pattern is too large"; return 0; }
    }
    return 1;
}
static int r_cat(Re *re, int depth) {
    while (*re->p && *re->p != '|' && *re->p != ')') if (!r_rep(re, depth)) return 0;
    return 1;
}
static int r_alt(Re *re, int depth) {
    if (depth > 200) { re->why = "a pattern is too deep"; return 0; }
    int from = re->n, *jump = NULL, js = 0;
    if (!r_cat(re, depth)) return 0;
    while (*re->p == '|') {
        re->p++;
        r_insert(re, from, R_SPLIT);                      // try what stands first, and what comes after the bar second
        jump = realloc(jump, sizeof *jump * (size_t)(js + 1)); if (!jump) die("out of memory");
        jump[js++] = r_emit(re, R_JMP, 0, 0);
        re->code[from] = (RInst){R_SPLIT, from + 1, re->n};
        from = re->n;
        if (!r_cat(re, depth)) return 0;
    }
    for (int k = 0; k < js; k++) re->code[jump[k]].x = re->n;
    free(jump);
    return 1;
}
// a pattern made ready, or nothing and the reason. lines: ^ and $ also stand at the ends of every line
TOOL Re *pattern(const char *text, int lines, const char **why) {
    Re *re = need(sizeof *re); re->p = text; re->lines = lines;
    int ok = r_alt(re, 0);
    if (ok && *re->p) { re->why = "a group is closed that was never opened"; ok = 0; }
    if (!ok) { if (why) *why = re->why ? re->why : "a pattern is not read"; return NULL; }
    r_emit(re, R_MATCH, 0, 0);
    return re;
}
static int r_wordy(const char *s, size_t n, size_t i) { return i < n && ((unsigned char)s[i] < 128) && (isalnum((unsigned char)s[i]) || s[i] == '_'); }
// the first match in a text of n bytes at or after from: 1 and its ends, or 0. a place in the pattern met twice at one place in the text is followed once,
// so the work is the size of the pattern times the size of the text, and a loop that takes nothing in does not go round
TOOL int match_in(const Re *re, const char *s, size_t n, size_t from, size_t *a, size_t *b) {
    typedef struct { int pc; size_t i, start; } Way;
    size_t span = n - from + 1, bits = (size_t)re->n * span;
    if (bits / span != (size_t)re->n || bits > ((size_t)1 << 33)) die("a text of %zu bytes is too large for a pattern of %d steps", n, re->n);
    unsigned char *seen = need(bits / 8 + 1);
    Way *way = need(sizeof *way * 64); size_t ways = 0, cap = 64; int got = 0;
    for (size_t start = from; start <= n && !got; start++) {
        way[ways++] = (Way){0, start, start};
        while (ways && !got) {
            Way w = way[--ways]; int pc = w.pc; size_t i = w.i;
            for (;;) {
                size_t bit = (size_t)pc * span + (i - from);
                if (seen[bit >> 3] >> (bit & 7) & 1) break;
                seen[bit >> 3] |= (unsigned char)(1 << (bit & 7));
                const RInst *in = &re->code[pc]; int go = 0;
                switch (in->op) {
                case R_CHAR: go = i < n && (unsigned char)s[i] == in->x; if (go) i++; break;
                case R_ANY: go = i < n && s[i] != '\n'; if (go) i++; break;
                case R_SET: go = i < n && (re->set[in->x][(unsigned char)s[i] >> 3] >> ((unsigned char)s[i] & 7) & 1); if (go) i++; break;
                case R_BOL: go = i == 0 || (re->lines && s[i - 1] == '\n'); break;
                case R_EOL: go = i == n || (i + 1 == n && s[i] == '\n') || (re->lines && s[i] == '\n'); break;
                case R_WORD: go = r_wordy(s, n, i) != (i > 0 && r_wordy(s, n, i - 1)); break;
                case R_NOWORD: go = r_wordy(s, n, i) == (i > 0 && r_wordy(s, n, i - 1)); break;
                case R_JMP: pc = in->x; continue;
                case R_SPLIT:
                    if (ways == cap) { cap *= 2; way = realloc(way, sizeof *way * cap); if (!way) die("out of memory"); }
                    way[ways++] = (Way){in->y, i, w.start}; pc = in->x; continue;
                case R_MATCH: if (a) *a = w.start; if (b) *b = i; got = 1; break;
                }
                if (got || !go) break;
                pc++;
            }
        }
    }
    free(way); free(seen);
    return got;
}
TOOL int matches(const Re *re, const char *s) { return match_in(re, s, strlen(s), 0, NULL, NULL); }
// how many matches a text holds, one after another
TOOL size_t finds(const Re *re, const char *s) {
    size_t n = strlen(s), from = 0, a, b, k = 0;
    while (from <= n && match_in(re, s, n, from, &a, &b)) { k++; from = b > a ? b : b + 1; }
    return k;
}
// a pattern the tool itself wrote, which has to be read
TOOL Re *own(const char *text, int lines) { const char *why; Re *re = pattern(text, lines, &why); if (!re) die("%s: %s", text, why); return re; }

#endif
#endif
