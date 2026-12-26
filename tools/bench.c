// bench: one file, eight files and twelve revisions, timed on the upstream lean and on glean in alternate order.
// wall time includes startup, diagnostics and shutdown. ROUNDS and EDITS change how often and how many.
#include "tool.h"
#include <sys/utsname.h>

static char *lean, *glean, *path_env;
static int rounds, edits;
static char **revision; static int *turned; static char *payload;
static char *file[8];

static char *invoke(char *const argv[], const char *input, int code) {
    const char *env[] = {path_env, NULL};
    Ran r = run(argv, (How){.input = input, .env = env, .seconds = 180});
    if (r.code != code) die("bench: %s came back with %d\n%.500s%.500s", argv[0], r.code, r.out, r.err);
    return r.out;
}
static void fresh(void) { for (int i = 0; i < edits; i++) invoke(ARGV(lean, "--json", "--stdin", "Trial.lean"), revision[i], turned[i]); }
static void resident(void) {
    List rows = lines(invoke(ARGV(glean, "--session", "Trial.lean"), payload, 0));
    if ((int)rows.n != edits) die("bench: a session answered %zu of %d edits", rows.n, edits);
    for (int i = 0; i < edits; i++) { const char *why; const J *r = json(rows.v[i], &why); if (!r || !is(at(r, "accepted"), turned[i] ? J_FALSE : J_TRUE)) die("bench: a session accepted or turned away the wrong revision"); }
}
static void one(void) { invoke(ARGV(lean, file[0]), NULL, 0); }
static void single(void) { invoke(ARGV(glean, file[0]), NULL, 0); }
static void batch(void) { invoke(ARGV(glean, "--batch", file[0], file[1], file[2], file[3], file[4], file[5], file[6], file[7]), NULL, 0); }
static void serial(void) { for (int i = 0; i < 8; i++) invoke(ARGV(lean, file[i]), NULL, 0); }

static void measure(Buf *out, const char *name, void (*a)(void), void (*b)(void), int last) {
    double *row[2] = {need(sizeof(double) * (size_t)rounds), need(sizeof(double) * (size_t)rounds)};
    for (int k = 0; k < rounds; k++) for (int t = 0; t < 2; t++) {
        int i = t ? 1 - k % 2 : k % 2; double began = now_ms();
        (i ? b : a)();
        row[i][k] = now_ms() - began;
    }
    double med[2] = {median(row[0], (size_t)rounds), median(row[1], (size_t)rounds)};
    Buf line = {0}; add(&line, "{\"lean_ms\": "); numbers(&line, row[0], (size_t)rounds, 3); add(&line, ", \"glean_ms\": "); numbers(&line, row[1], (size_t)rounds, 3);
    add(&line, ", \"median_ms\": "); numbers(&line, med, 2, 3); addf(&line, ", \"ratio\": %s}", number(med[0] / med[1], 2));
    printf("%s %s\n", name, line.s); fflush(stdout);
    addf(out, "  \"%s\": %s%s\n", name, line.s, last ? "" : ",");
}

int main(void) {
    char *root = real(".");
    lean = at_path(asked(ARGV("lean", "--print-prefix"), NULL), "bin/lean"); glean = at_path(root, ".build/toolchain/bin/glean");
    path_env = say("LEAN_PATH=%s/.build/lean", root);
    rounds = getenv("ROUNDS") ? atoi(getenv("ROUNDS")) : 5; edits = getenv("EDITS") ? atoi(getenv("EDITS")) : 12;
    if (rounds <= 0 || edits <= 0) die("bench: ROUNDS and EDITS are more than nothing");
    char *work = tempdir(at_path(root, ".build")), *model = slurp("proofs/lean/model.lean", NULL);
    if (!model) die("bench: proofs/lean/model.lean cannot be read");
    char *cut = strstr(model, "#print axioms"); if (cut) *cut = 0;
    char *prefix = say("%s\nend Glean\ntheorem trial : ", model);
    revision = need(sizeof *revision * (size_t)edits); turned = need(sizeof *turned * (size_t)edits);
    Buf commands = {0}; int accepted = 0;
    for (int i = 0; i < edits; i++) {
        turned[i] = i % 3 == 2; accepted += !turned[i];
        char *body = say("%d + 1 = %d := rfl\n", i, i + 1 + turned[i]);
        revision[i] = say("%s%s", prefix, body);
        if (!i) { add(&commands, "{\"op\": \"check\", \"text\": "); json_string(&commands, revision[0]); add(&commands, "}\n"); }
        else { addf(&commands, "{\"op\": \"edit\", \"start\": %zu, \"stop\": %zu, \"text\": ", points(prefix), points(revision[i - 1])); json_string(&commands, body); add(&commands, "}\n"); }
    }
    payload = commands.s;
    for (int i = 0; i < 8; i++) { file[i] = say("%s/Independent%d.lean", work, i); spit_text(file[i], say("import Lean\nprivate def i := %d\nexample : i + 1 = %d := rfl\n", i, i + 1)); }
    one(); single();
    struct utsname u; uname(&u);
    Buf out = {0}; add(&out, "{\n");
    addf(&out, "  \"platform\": \"%s\",\n  \"machine\": \"%s\",\n  \"version\": ", u.sysname, u.machine); json_string(&out, strip(invoke(ARGV(lean, "--version"), NULL, 0)));
    addf(&out, ",\n  \"rounds\": %d,\n  \"revisions\": %d,\n  \"accepted\": %d,\n  \"files\": 8,\n", rounds, edits, accepted);
    measure(&out, "single", one, single, 0); measure(&out, "batch", serial, batch, 0); measure(&out, "session", fresh, resident, 1);
    add(&out, "}\n");
    spit(".build/bench.json", out.s, out.n);
    rmtree(work);
    return 0;
}
