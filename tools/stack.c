// stack: the five pin each other.
//
// process, retrieval, light, touch and language are qbit, pbit, liquidlight, softpoint and glean. the laws of the first four are
// glean files, and they are carried here byte for byte under stack/ beside the lock of each. the lock of glean names every carried
// byte and the commit it came from. the lock of each of the four names this glean: its version and the bytes of its kernel, and
// the commit it was last checked by. so this holds each of the five to the other four, and then does what a pin is for: it checks
// every carried law and walks its journeys out and back, and each says what its own repository says it says.
#include "tool.h"

static const char *names[] = {"qbit", "pbit", "liquidlight", "softpoint"};
static const char *field(const J *o, const char *key, const char *of) {
    const char *s = str(at(o, key));
    if (!s) die("stack: %s has no %s", of, key);
    return s;
}
static J *read_json(const char *path) {
    const char *why = NULL;
    J *j = json(slurp(path, NULL), &why);
    if (!j) die("stack: %s is not read: %s", path, why);
    return j;
}
static int hex40(const char *s) { size_t n = strlen(s); if (n != 40) return 0; for (size_t i = 0; i < n; i++) if (!isxdigit((unsigned char)s[i]) || isupper((unsigned char)s[i])) return 0; return 1; }
static int has_line(const char *text, const char *line) {
    List l = lines(text);
    for (size_t i = 0; i < l.n; i++) if (!strcmp(l.v[i], line)) return 1;
    return 0;
}

int main(int argc, char **argv) {
    const char *glean = argc > 1 ? real(argv[1]) : real(".build/toolchain/bin/glean");
    if (!glean || !is_file(glean)) die("stack: build glean first");
    if (argc > 2 && chdir(argv[2])) die("stack: %s: %s", argv[2], strerror(errno));
    J *lock = read_json("architecture-lock.json"), *stack = at(lock, "stack");
    if (!stack) die("stack: the lock of glean names no stack");
    // this glean: its version as it says it, and the bytes of its kernel
    char *said = asked(ARGV((char *)glean, "--glean-version"), NULL);
    if (!starts(said, "glean ")) die("stack: glean does not say what it is");
    char *version = keep(said + 6, strcspn(said + 6, " \n"));
    J *kernel = at(stack, "kernel");
    const char *kernel_file = field(kernel, "file", "the kernel"), *kernel_sha = field(kernel, "sha256", "the kernel");
    if (strcmp(sha_file(kernel_file), kernel_sha)) die("stack: %s is not the kernel the lock names", kernel_file);

    J *of = at(stack, "of");
    if (!is(of, J_ARR) || of->len != 4) die("stack: the lock of glean names %zu of the other four", is(of, J_ARR) ? of->len : (size_t)0);
    const char *commit[4] = {0}, *by = NULL;
    List carried = {0};
    size_t checked = 0;
    for (size_t n = 0; n < 4; n++) {
        const J *one = NULL;
        for (size_t i = 0; i < of->len; i++) if (!strcmp(field(of->v[i], "repo", "an entry of the stack"), names[n])) one = of->v[i];
        if (!one) die("stack: the lock of glean does not name %s", names[n]);
        commit[n] = field(one, "commit", names[n]);
        if (!hex40(commit[n])) die("stack: %s is named by %s, which is not a commit", names[n], commit[n]);
        // the lock of the other, byte for byte
        J *lk = at(one, "lock");
        const char *lock_at = field(lk, "at", names[n]);
        if (!is_file(lock_at) || strcmp(sha_file(lock_at), field(lk, "sha256", names[n]))) die("stack: %s is not the lock of %s that is pinned", lock_at, names[n]);
        push(&carried, copy_of(lock_at));
        // it names this glean
        J *theirs = at(read_json(lock_at), "stack"), *g = at(theirs, "glean");
        if (!g) die("stack: the lock of %s names no glean", names[n]);
        if (strcmp(field(g, "version", names[n]), version)) die("stack: %s names glean %s, and this is glean %s", names[n], field(g, "version", names[n]), version);
        if (strcmp(field(g, "kernel", names[n]), kernel_file) || strcmp(field(g, "sha256", names[n]), kernel_sha)) die("stack: %s names another kernel than this one", names[n]);
        const char *theirs_by = field(g, "commit", names[n]);
        if (!hex40(theirs_by)) die("stack: %s names glean by %s, which is not a commit", names[n], theirs_by);
        if (by && strcmp(by, theirs_by)) die("stack: %s names glean at %.7s and another names it at %.7s", names[n], theirs_by, by);
        by = theirs_by;
        // its laws, as it names them and as they are carried
        J *laws = at(theirs, "laws"), *mine = at(one, "laws");
        if (!is(laws, J_ARR) || !laws->len || !is(mine, J_ARR) || mine->len != laws->len) die("stack: the laws of %s are not the ones carried", names[n]);
        for (size_t i = 0; i < laws->len; i++) {
            const char *file = field(laws->v[i], "file", names[n]), *sha = field(laws->v[i], "sha256", names[n]);
            const J *held = NULL;
            for (size_t k = 0; k < mine->len; k++) if (!strcmp(field(mine->v[k], "file", names[n]), file)) held = mine->v[k];
            if (!held) die("stack: %s of %s is not carried", file, names[n]);
            const char *here = field(held, "at", names[n]);
            if (!ends(here, ".glean")) die("stack: %s is not a glean file", here);
            if (strcmp(field(held, "sha256", names[n]), sha) || !is_file(here) || strcmp(sha_file(here), sha)) die("stack: %s is not the %s that %s names", here, file, names[n]);
            push(&carried, copy_of(here));
            // checked, and walked out and back, and it says what its repository says it says
            Ran r = run(ARGV((char *)glean, "--run", (char *)here), (How){.seconds = 600});
            if (r.code) die("stack: %s of %s did not come back\n%s%s", file, names[n], r.out, r.err);
            J *says = at(laws->v[i], "says");
            if (!is(says, J_ARR) || !says->len) die("stack: %s says nothing of %s", names[n], file);
            for (size_t k = 0; k < says->len; k++)
                if (!str(says->v[k]) || !has_line(r.out, str(says->v[k]))) die("stack: %s of %s does not say: %s", file, names[n], str(says->v[k]) ? str(says->v[k]) : "?");
            checked++;
        }
    }
    // nothing is carried that is not pinned
    List under = {0}; found_all("stack", "stack", &under);
    for (size_t i = 0; i < under.n; i++) if (!is_dir(under.v[i]) && !has(&carried, under.v[i])) die("stack: %s is carried and no lock names it", under.v[i]);
    // the fifth is glean, and its own law is the cursor of the machine
    const char *cursor = str(at(at(at(lock, "law"), "machine"), "cursor"));
    if (!cursor || !ends(cursor, ".glean")) die("stack: the lock of glean names no cursor");
    Ran r = run(ARGV((char *)glean, (char *)cursor), (How){.seconds = 600});
    if (r.code) die("stack: %s is refused\n%s%s", cursor, r.out, r.err);
    checked++;
    printf("stack: qbit %.7s, pbit %.7s, liquidlight %.7s, softpoint %.7s and glean %.7s pin each other, %zu glean files checked\n", commit[0], commit[1], commit[2], commit[3], by, checked);
    return 0;
}
