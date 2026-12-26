// compile: eight new modules compiled by eight calls of lean and by one call of glean, the objects imported by lean, and a broken set turned away.
#include "tool.h"

static char *project, *lean, *glean;
static char *file[8];

static Ran go(int expected, const char *inputs, char *const argv[]) {
    const char *env[] = {say("LEAN_PATH=%s", inputs), NULL};
    Ran r = run(argv, (How){.cwd = project, .env = env, .seconds = 120});
    if (r.code != expected) die("compile: %s came back with %d\n%.1000s%.1000s", argv[0], r.code, r.out, r.err);
    return r;
}
static void compile_set(int by_glean, const char *dest) {
    if (by_glean) { go(0, "", ARGV(glean, "--compile-batch", (char *)dest, file[0], file[1], file[2], file[3], file[4], file[5], file[6], file[7])); return; }
    mkdirs(at_path(dest, "Group"));
    for (int i = 0; i < 8; i++) go(0, "", ARGV(lean, "-o", say("%s/Group/Mod%d.olean", dest, i), file[i]));
}
static char *audit(const char *dest) {
    List top = listdir(dest), in = listdir(at_path(dest, "Group")); size_t objects = 0;
    for (size_t i = 0; i < top.n; i++) if (ends(top.v[i], ".olean")) die("compile: an object stands outside its folder: %s", top.v[i]);
    for (size_t i = 0; i < in.n; i++) if (ends(in.v[i], ".olean")) objects++;
    for (int i = 0; i < 8; i++) if (!is_file(say("%s/Group/Mod%d.olean", dest, i))) die("compile: Group/Mod%d.olean was not written", i);
    if (objects != 8) die("compile: %zu objects where 8 were asked for", objects);
    return go(0, dest, ARGV(lean, "Audit.lean")).out;
}

int main(void) {
    char *root = real(".");
    lean = at_path(asked(ARGV("lean", "--print-prefix"), root), "bin/lean"); glean = at_path(root, ".build/toolchain/bin/glean");
    project = tempdir(at_path(root, ".build")); mkdirs(at_path(project, "Group"));
    Buf audit_text = {0};
    for (int i = 0; i < 8; i++) {
        file[i] = say("Group/Mod%d.lean", i);
        spit_text(at_path(project, file[i]), say("import Lean\nprivate def x := %d\ntheorem checked%d : x + 1 = %d := rfl\n", i, i, i + 1));
        addf(&audit_text, "import Group.Mod%d\n", i);
    }
    for (int i = 0; i < 8; i++) addf(&audit_text, "#print axioms checked%d\n", i);
    spit_text(at_path(project, "Audit.lean"), audit_text.s);
    char *ref = NULL; double times[2][4];
    for (int i = 0; i < 4; i++) for (int t = 0; t < 2; t++) {
        int by_glean = i % 2 == 0 ? t : 1 - t; char *dest = say("%s/%s%d", project, by_glean ? "glean" : "lean", i);
        double began = now_ms(); compile_set(by_glean, dest); times[by_glean][i] = now_ms() - began;
        char *seen = audit(dest); if (!ref) ref = seen;
        if (strcmp(seen, ref) || lines(seen).n != 8) die("compile: the audit differs: %s", seen);
        printf("%s %d %s\n", by_glean ? "glean" : "lean", i, number(times[by_glean][i], 3)); fflush(stdout);
    }
    // the second source cannot refer to an earlier declaration without its import
    spit_text(at_path(project, "Broken.lean"), "import Lean\n#check checked0\n");
    spit_text(at_path(project, "Other.lean"), "import Std\nexample : 1 = 1 := rfl\n");
    char *got = go(1, "", ARGV(glean, "--compile-batch", at_path(project, "broken"), file[0], "Other.lean", "Broken.lean")).out;
    if (strcmp(got, go(1, "", ARGV(lean, "Broken.lean")).out) || is_there(say("%s/broken/Broken.olean", project))) die("compile: a declaration leaked from one file into the next: %s", got);
    spit_text(at_path(project, "False.lean"), "import Lean\nexample : 1 = 2 := rfl\n");
    got = go(1, "", ARGV(glean, "--compile-batch", at_path(project, "invalid"), "False.lean")).out;
    if (strcmp(got, go(1, "", ARGV(lean, "False.lean")).out) || is_there(say("%s/invalid/False.olean", project))) die("compile: a proof that is wrong was given an object: %s", got);
    printf("stock imports, private names, diagnostic parity and invalid proofs passed\n");
    double med[2] = {median(times[0], 4), median(times[1], 4)};
    Buf out = {0}; List said = lines(ref);
    add(&out, "{\n  \"run\": \"make bench\",\n  \"modules\": ["); for (int i = 0; i < 8; i++) addf(&out, "%s\"Group.Mod%d\"", i ? ", " : "", i);
    add(&out, "],\n  \"rounds\": 4,\n  \"unit\": \"ms\",\n  \"baseline\": \"Eight lean -o invocations, one per module\",\n  \"candidate\": \"One glean --compile-batch invocation\",\n");
    add(&out, "  \"timed\": \"Directory creation, compilation and object writes. Stock imports run after timing.\",\n  \"upstream\": "); json_string(&out, strip(go(0, "", ARGV(lean, "--version")).out));
    add(&out, ",\n  \"audit\": ["); for (size_t i = 0; i < said.n; i++) { if (i) add(&out, ", "); json_string(&out, said.v[i]); }
    add(&out, "],\n  \"times\": {\"lean\": "); numbers(&out, times[0], 4, 3); add(&out, ", \"glean\": "); numbers(&out, times[1], 4, 3);
    addf(&out, "},\n  \"median_ms\": {\"lean\": %s, \"glean\": %s},\n  \"ratio\": %s\n}\n", number(med[0], 3), number(med[1], 3), number(med[0] / med[1], 2));
    spit(at_path(root, ".build/compile.json"), out.s, out.n);
    printf("lean %s ms, glean %s ms, ratio %s\n", number(med[0], 3), number(med[1], 3), number(med[0] / med[1], 2));
    rmtree(project);
    return 0;
}
