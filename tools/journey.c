// journey: a local lake project, compilation, imported proofs, rejected edits and branch replay, each held against the upstream lean.
#include "tool.h"

static const char *path_now = "LEAN_PATH=.";

// a command that has to come back with 0, or with 1 when it is meant to be turned away. what it said is returned
static char *go(int ok, const char *input, char *const argv[]) {
    const char *env[] = {path_now, NULL};
    Ran r = run(argv, (How){.input = input, .env = env, .seconds = 90});
    if (r.code != (ok ? 0 : 1)) die("journey: %s came back with %d\n%s%s", argv[0], r.code, r.out, r.err);
    return r.out;
}
static void must(int ok, const char *what) { if (!ok) die("journey: %s", what); }
static const J *row(const List *rows, size_t i) { const char *why; const J *j = json(rows->v[i], &why); if (!j) die("journey: a session row is not json: %s", why); return j; }
static char *shown(const J *j) { Buf b = {0}; json_out(&b, j); return b.s; }
static char *datas(const J *messages) {     // what each message says, one after another
    Buf b = {0}; put(&b, "", 0);
    for (size_t i = 0; is(messages, J_ARR) && i < messages->len; i++) { json_out(&b, at(messages->v[i], "data")); add(&b, "\n"); }
    return b.s;
}

int main(void) {
    char *root = real("."), *tools = at_path(root, ".build/toolchain/bin"), *g = at_path(tools, "glean"), *lake = at_path(tools, "lake");
    char *lean = at_path(asked(ARGV("lean", "--print-prefix"), root), "bin/lean");
    char *work = tempdir(at_path(root, ".build"));
    if (chdir(work)) die("journey: %s", strerror(errno));

    spit_text("lakefile.toml", "name = \"trial\"\n[[lean_lib]]\nname = \"Trial\"\n");
    spit_text("Trial.lean", "def twice (n : Nat) := n+n\n");
    must(strstr(go(1, NULL, ARGV(lake, "env", "lean", "--glean-version")), "glean 0.14.0") != NULL, "lake does not find glean 0.14.0");
    go(1, NULL, ARGV(lake, "build", "Trial"));
    must(is_file(".lake/build/lib/lean/Trial.olean"), "lake built no object");
    go(1, NULL, ARGV(g, "-o", "Trial.olean", "-i", "Trial.ilean", "-c", "Trial.c", "Trial.lean"));
    must(size_of("Trial.olean") > 0 && size_of("Trial.ilean") > 0 && size_of("Trial.c") > 0, "an object, an index or the c is empty");
    spit_text("Run.lean", "import Trial\ndef main : IO Unit := IO.println (twice 21)\n");
    must(!strcmp(strip(go(1, NULL, ARGV(g, "--run", "Run.lean"))), "42"), "--run did not say 42");
    must(!strcmp(go(1, "#eval 3 * 14\n", ARGV(g, "--stdin")), "42\n"), "--stdin did not say 42");

    const char *prefix = "import Trial\n-- α β γ\ntheorem h : twice 21 = ";
    char *text = say("%s42 := rfl\n", prefix), *bad = say("%s43 := rfl\n", prefix);
    spit_text("A.lean", text);
    spit_text("B.lean", "import Trial\nexample : twice 21 = 42 := h\n");
    spit_text("C.lean", "import Trial\nprivate def h := twice 21\n#eval h\n");
    spit_text("D.lean", "import Std\n#check Nat\n");
    char *apart = say("%s%s%s%s", go(1, NULL, ARGV(lean, "A.lean")), go(1, NULL, ARGV(lean, "C.lean")), go(1, NULL, ARGV(lean, "D.lean")), go(1, NULL, ARGV(lean, "A.lean")));
    must(!strcmp(go(1, NULL, ARGV(g, "--batch", "A.lean", "C.lean", "D.lean", "A.lean")), apart), "--batch does not say what lean says of each file");
    char *turned = go(0, NULL, ARGV(lean, "B.lean"));
    must(!strcmp(go(0, NULL, ARGV(g, "--batch", "A.lean", "B.lean")), turned), "--batch let a name pass from one file to the next");
    must(!strcmp(go(0, NULL, ARGV(g, "B.lean")), turned), "glean and lean turn B away in different words");

    size_t at_ = points(prefix); Buf edits = {0};
    add(&edits, "{\"op\": \"read\"}\n");
    addf(&edits, "{\"op\": \"edit\", \"start\": %zu, \"stop\": %zu, \"text\": \"43\"}\n", at_, at_ + 2);
    add(&edits, "{\"op\": \"undo\"}\n");
    add(&edits, "{\"op\": \"check\", \"text\": "); json_string(&edits, say("%s#check h\n", text)); add(&edits, "}\n");
    add(&edits, "{\"op\": \"redo\", \"revision\": 2}\n{\"op\": \"undo\"}\n{\"op\": \"redo\", \"revision\": 2}\n");
    add(&edits, "{\"op\": \"edit\", \"start\": 2, \"stop\": 999, \"text\": \"\"}\n");
    add(&edits, "{\"op\": \"check\", \"text\": "); json_string(&edits, text); add(&edits, "}\n");
    add(&edits, "{\"op\": \"check\", \"text\": \"theorem removed : twice 21 = 42 := rfl\\n\"}\n");
    add(&edits, "{\"op\": \"check\", \"text\": \"import Trial\\nexample : twice 21 = 42 := rfl\\n\"}\n");
    List rows = lines(go(1, edits.s, ARGV(g, "--session", "A.lean")));
    must(rows.n == 11, "a session did not answer every edit");
    const int revision[11] = {1, 2, 1, 3, 0, 1, 2, 0, 4, 5, 6}, accepted[11] = {1, 0, 1, 1, -1, 1, 0, -1, 1, 0, 1};
    for (size_t i = 0; i < 11; i++) {
        const J *r = row(&rows, i), *rev = at(r, "revision"), *acc = at(r, "accepted");
        must(revision[i] ? is_whole(rev) && rev->i == revision[i] : !rev || rev->k == J_NULL, "a session gave a revision another number");
        must(accepted[i] < 0 ? !acc || acc->k == J_NULL : is(acc, accepted[i] ? J_TRUE : J_FALSE), "a session accepted or turned away the wrong edit");
    }
    must(!strcmp(shown(at(row(&rows, 1), "messages")), shown(at(row(&rows, 6), "messages"))), "a branch replayed says something else than it said");
    must(at(row(&rows, 4), "error") && at(row(&rows, 7), "error"), "an edit that cannot be made was not an error");
    spit_text("A.lean", bad);
    List said = lines(go(0, NULL, ARGV(lean, "--json", "A.lean"))); Buf upstream = {0}; put(&upstream, "", 0);
    for (size_t i = 0; i < said.n; i++) { const char *why; const J *m = json(said.v[i], &why); if (!m) die("journey: lean --json: %s", why); json_out(&upstream, at(m, "data")); add(&upstream, "\n"); }
    must(!strcmp(datas(at(row(&rows, 1), "messages")), upstream.s), "a session and lean say different things of a wrong proof");
    printf("lake build, olean import, ilean, C, run, stdin, batch isolation, edits and branch replay passed\n"); fflush(stdout);

    spit_text("A.lean", text);
    spit_text("E.lean", "import Trial\nprivate def h := 12\ntheorem n : h = 12 := rfl\n");
    go(1, NULL, ARGV(g, "--compile-batch", "objects", "A.lean", "D.lean", "E.lean"));
    spit_text("Together.lean", "import A\nimport D\nimport E\n#print axioms n\n");
    path_now = "LEAN_PATH=objects:.";
    must(strstr(go(1, NULL, ARGV(lean, "Together.lean")), "'n' does not depend on any axioms") != NULL, "the objects compiled together do not check with lean");
    path_now = "LEAN_PATH=.";
    must(!strcmp(go(0, NULL, ARGV(g, "--compile-batch", "separate", "A.lean", "B.lean")), go(0, NULL, ARGV(lean, "B.lean"))), "--compile-batch let a name pass from one file to the next");
    must(!is_there("separate/B.olean"), "an object was written for a file that was turned away");
    printf("compiled mixed imports, checked the combined objects with Lean and rejected declaration leakage\n");
    if (chdir(root)) die("journey: %s", strerror(errno));
    rmtree(work);
    return 0;
}
