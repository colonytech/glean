// carry: the laws of the other four are brought here byte for byte, and pinned.
//
// carry DIR, where DIR holds clones of qbit, pbit, liquidlight and softpoint, each clean and standing on the commit to pin. the
// lock of each names its laws. those files and the lock itself are copied under stack/, the lock of glean is given their commits
// and the sha256 of every carried byte, and where glean already holds bytes of one of them (the page, the bank, the proof of the
// coordinates) those bytes are held to the clone and named by the same commit. so glean names one commit of each. `make stack`
// then holds the five to each other.
#include "tool.h"

static const char *names[] = {"qbit", "pbit", "liquidlight", "softpoint"};
static J *read_json(const char *path) {
    const char *why = NULL;
    J *j = json(slurp(path, NULL), &why);
    if (!j) die("carry: %s is not read: %s", path, why);
    return j;
}
static const char *field(const J *o, const char *key, const char *of) {
    const char *s = str(at(o, key));
    if (!s) die("carry: %s has no %s", of, key);
    return s;
}
// a byte of glean that came from one of the four is the byte the clone holds, or nothing is carried
static void held(const J *entry, const char *dir, const char *name, const char *fallback) {
    if (!entry) return;
    const char *from = str(at(entry, "from"));
    if (!from || strcmp(from, say("colonytech/%s", name))) return;
    const char *there = str(at(entry, "at")) ? str(at(entry, "at")) : fallback;
    char *theirs = at_path(dir, there);
    if (!is_file(theirs) || strcmp(sha_file(theirs), field(entry, "sha256", name))) die("carry: %s of %s is no longer the %s that glean holds", there, name, field(entry, "file", name));
}

int main(int argc, char **argv) {
    if (argc != 2) die("carry DIR, where DIR holds qbit, pbit, liquidlight and softpoint");
    char *text = slurp("architecture-lock.json", NULL);
    J *lock = read_json("architecture-lock.json"), *law = at(lock, "law");
    const char *kernel = field(law, "kernel", "the lock of glean");
    Buf s = {0};
    addf(&s, "  \"stack\": {\n    \"schema\": \"colony.stack.v1\",\n    \"kernel\": {\n      \"file\": \"%s\",\n      \"sha256\": \"%s\"\n    },\n    \"of\": [\n", kernel, sha_file(kernel));
    for (size_t n = 0; n < 4; n++) {
        char *dir = at_path(argv[1], names[n]);
        if (!is_dir(dir)) die("carry: %s is not there", dir);
        if (*asked(ARGV("git", "-C", dir, "status", "--porcelain"), NULL)) die("carry: %s has changes that no commit holds", dir);
        char *commit = asked(ARGV("git", "-C", dir, "rev-parse", "HEAD"), NULL);
        // what glean already holds of it
        held(at(law, "state"), dir, names[n], "proofs/lean/state.lean");
        J *hardware = at(at(law, "machine"), "hardware");
        for (size_t i = 0; is(hardware, J_ARR) && i < hardware->len; i++) held(hardware->v[i], dir, names[n], NULL);
        // one commit of it in the whole lock
        char *mark = say("\"from\": \"colonytech/%s\"", names[n]);
        for (char *p = strstr(text, mark); p; p = strstr(p + 1, mark)) {
            char *c = strstr(p, "\"commit\": \"");
            if (!c || strlen(c) < 51) die("carry: a byte of %s in the lock has no commit", names[n]);
            memcpy(c + 11, commit, 40);
        }
        // its lock and its laws
        char *under = say("stack/%s", names[n]);
        rmtree(under);
        char *lock_at = at_path(under, "architecture-lock.json");
        mkdirs(under); copy_file(at_path(dir, "architecture-lock.json"), lock_at);
        J *laws = at(at(read_json(lock_at), "stack"), "laws");
        if (!is(laws, J_ARR) || !laws->len) die("carry: the lock of %s names no laws", names[n]);
        addf(&s, "      {\n        \"repo\": \"%s\",\n        \"commit\": \"%s\",\n        \"lock\": {\n          \"at\": \"%s\",\n          \"sha256\": \"%s\"\n        },\n        \"laws\": [\n", names[n], commit, lock_at, sha_file(lock_at));
        for (size_t i = 0; i < laws->len; i++) {
            const char *file = field(laws->v[i], "file", names[n]);
            if (strstr(file, "..") || file[0] == '/' || !ends(file, ".glean")) die("carry: %s of %s is not a glean file of its own repository", file, names[n]);
            char *here = at_path(under, file), *slash = strrchr(here, '/');
            char *folder = keep(here, (size_t)(slash - here));
            mkdirs(folder); copy_file(at_path(dir, file), here);
            if (strcmp(sha_file(here), field(laws->v[i], "sha256", names[n]))) die("carry: %s of %s is not the file its lock names", file, names[n]);
            addf(&s, "          {\n            \"file\": \"%s\",\n            \"at\": \"%s\",\n            \"sha256\": \"%s\"\n          }%s\n", file, here, sha_file(here), i + 1 < laws->len ? "," : "");
        }
        addf(&s, "        ]\n      }%s\n", n < 3 ? "," : "");
        printf("carry: %s %.7s, %zu %s\n", names[n], commit, laws->len, laws->len == 1 ? "law" : "laws");
    }
    add(&s, "    ]\n  }\n}\n");
    // the stack is the last thing the lock says
    char *was = strstr(text, "\n  \"stack\": {"), *end = was ? was : strrchr(text, '}');
    if (!end) die("carry: the lock of glean does not end");
    while (end > text && (end[-1] == ' ' || end[-1] == '\n' || end[-1] == ',')) end--;
    Buf out = {0}; put(&out, text, (size_t)(end - text)); add(&out, ",\n"); add(&out, s.s);
    const char *why = NULL;
    if (!json(out.s, &why)) die("carry: the lock would not be read: %s", why);
    spit_text("architecture-lock.json", out.s);
    return 0;
}
