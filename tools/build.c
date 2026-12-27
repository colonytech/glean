// build: the toolchain, built beside the pinned upstream libraries. elan's defaults are left as they are.
//
// the model, the session and the language are checked by the upstream lean, and every theorem the lock asks for has to report
// its axioms. the editor is made from the exact FileWorker source that lean 4.35.0 ships. then the c is compiled and linked
// into one program, glean, which stands in a toolchain of its own under .build/toolchain. the machine inside it is made of the page of
// qbit and the bank of pbit, held here byte for byte at their commits, and of its own cursor, which is a glean program printed here.
#include "tool.h"

static char *root, *build, *lib, *c, *lean;
static List allowed, seen;

static void must(char *const argv[]) {
    Ran r = run(argv, (How){0});
    fputs(r.out, stdout); fputs(r.err, stderr); fflush(NULL);
    if (r.code) die("%s came back with %d", argv[0], r.code);
}
static List words_of(const J *j) { List l = {0}; if (is(j, J_ARR)) for (size_t i = 0; i < j->len; i++) if (str(j->v[i])) push(&l, j->v[i]->s); return l; }
static char *dotted(const char *name) { return replaced(name, "/", "."); }

// one module checked by lean: its object beside the others, its c kept, and what it said returned
static char *module(const char *from, const char *name) {
    char *object = say("%s/%s.olean", lib, name), *slash = strrchr(object, '/'), *stem = dotted(name);
    *slash = 0; mkdirs(object); *slash = '/';
    Ran r = run(ARGV(lean, "-DwarningAsError=true", "-R", (char *)from, "-c", say("%s/%s.c", c, stem), "-o", object, say("%s/%s.lean", from, name)), (How){0});
    fputs(r.err, stderr);
    spit(say("%s/%s.log", build, stem), r.out, r.out_n);
    if (r.code) die("%s", *r.out ? r.out : say("failed to compile %s", name));
    return r.out;
}
// the names that reported their axioms in a log. a proof left open or an axiom the lock does not allow stops the build
static void reports(const char *log) {
    if (strstr(log, "sorryAx")) die("unfinished proof");
    for (const char *p = log; (p = strstr(p, "depends on axioms:")); ) {
        p += 18; while (isspace((unsigned char)*p)) p++;
        if (*p != '[') continue;
        const char *close = strchr(p, ']'); if (!close) continue;
        char *list = keep(p + 1, (size_t)(close - p - 1));
        for (char *t = strtok(copy_of(list), ","); t; t = strtok(NULL, ",")) { char *x = strip(t); if (*x && !has(&allowed, x)) die("%s", list); }
    }
    List l = lines(log);
    for (size_t i = 0; i < l.n; i++) {
        const char *s = l.v[i], *q; if (s[0] != '\'' || !(q = strchr(s + 1, '\'')) || q == s + 1) continue;
        const char *rest = q + 1; if (!isspace((unsigned char)*rest)) continue;
        while (isspace((unsigned char)*rest)) rest++;
        if (!starts(rest, "depends on axioms") && !starts(rest, "does not depend on any axioms")) continue;
        char *name = keep(s + 1, (size_t)(q - s - 1)); if (!has(&seen, name)) push(&seen, name);
    }
}

#include "library.h"

// the editor: lean's own FileWorker, with the session bank put where its snapshots are made and reported
static char *body;
static void once(const char *a, const char *b) {
    if (count(body, a) != 1) die("incompatible worker source: %s", a);
    body = replaced(body, a, b);
}
static void worker(const char *prefix, const char *to) {
    char *shell = slurp(say("%s/src/lean/Lean/Shell.lean", prefix), NULL);
    body = slurp(say("%s/src/lean/Lean/Server/FileWorker.lean", prefix), NULL);
    if (!body || !shell) die("the source of lean is not under %s", prefix);
    once("module\n\nprelude", "import Lean\nimport history");
    body = replaced(replaced(body, "public import ", "import "), "public section", "");
    once("namespace Lean.Server.FileWorker", "namespace Lean.Server.FileWorker.GleanWorker");
    once("end Lean.Server.FileWorker", "end Lean.Server.FileWorker.GleanWorker");
    char *start = strstr(body, "  register_builtin_option server.reportDelayMs"), *end = start ? strstr(start, "  /--") : NULL;
    if (!end) die("incompatible worker source: server.reportDelayMs");
    body = say("%.*s%s", (int)(start - body), body, end);
    once("server.reportDelayMs.get ctx.cmdlineOpts", "ctx.cmdlineOpts.get `server.reportDelayMs (if (← ctx.gleanBank.get).2.isSome then 0 else 200)");
    once("  processor                :", "  gleanBank : Glean.Editor.Ready\n  processor                :");
    once("    let processor ← Language.mkIncrementalProcessor processor",
         "    let gleanBank ← IO.mkRef (({} : Glean.Editor.History), none)\n"
         "    let traceHits := (← IO.getEnv \"GLEAN_TRACE\") == some \"1\"\n"
         "    let processor ← Glean.Editor.processor gleanBank processor traceHits");
    once("      processor\n      clientHasWidgets", "      processor\n      gleanBank\n      clientHasWidgets");
    once("      -- callback at the end of reporting",
         "      unless st.hasFatal do\n"
         "        Glean.Editor.complete ctx.gleanBank doc.initSnap\n"
         "      -- callback at the end of reporting");
    char *from = strstr(shell, "def setConfigOption "), *till = from ? strstr(from, "/--\nProcess a command-line option") : NULL;
    if (!till) die("incompatible worker source: setConfigOption");
    Buf b = {0};
    addf(&b, "%s\nnamespace Glean.Editor\nopen Lean\n%.*s\n", body, (int)(till - from), from);
    add(&b, "def run (args : List String) : IO UInt32 := do\n"
            "  let mut opts := ({} : Options)\n"
            "  for arg in args do\n"
            "    if let some flag := arg.dropPrefix? \"-D\" then\n"
            "      opts ← setConfigOption opts flag.copy\n"
            "  unsafe enableInitializersExecution\n"
            "  Lean.Server.FileWorker.GleanWorker.workerMain opts\n"
            "\n"
            "end Glean.Editor\n");
    spit(to, b.s, b.n);
}

int main(void) {
    root = real(".");
    char *text = slurp("architecture-lock.json", NULL); const char *why = "it is not here";
    const J *lock = text ? json(text, &why) : NULL; if (!lock) die("architecture-lock.json: %s. run this from the root of glean", why);
    const J *spec = at(lock, "lean_spec"), *law = at(lock, "law"), *state = at(law, "state");
    if (!spec || !state) die("architecture-lock.json does not say lean_spec and law.state");
    build = at_path(root, ".build"); lib = at_path(build, "lean"); c = at_path(build, "c");
    char *out = at_path(build, "toolchain");
    mkdirs(lib); mkdirs(c); mkdirs(at_path(out, "bin"));
    char *prefix = real(asked(ARGV("lean", "--print-prefix"), NULL));
    if (!strcmp(prefix, real(out))) die("select the upstream toolchain to bootstrap glean");
    lean = at_path(prefix, "bin/lean"); char *leanc = at_path(prefix, "bin/leanc");
    if (!strstr(asked(ARGV(lean, "--version"), NULL), "version 4.35.0,")) die("select leanprover/lean4:v4.35.0 for this checkout");
    setenv("LEAN_PATH", lib, 1);
    allowed = words_of(at(spec, "allowed_axioms"));

    // the language stands on qbit's arbitrary state, held here byte for byte at its commit
    char *held = sha_file(str(at(state, "file")));
    if (!held || strcmp(held, str(at(state, "sha256")))) die("%s is not the file of %s at %.7s", str(at(state, "file")), str(at(state, "from")), str(at(state, "commit")));
    reports(module("src", "qbit/state"));
    reports(module("src", "glean/step"));

    List files = words_of(at(spec, "required_files")); const char *proofs = str(at(spec, "root"));
    for (size_t i = 0; i < files.n; i++) {
        const char *name = strrchr(files.v[i], '/') ? strrchr(files.v[i], '/') + 1 : files.v[i], *dot = strrchr(name, '.');
        reports(module(proofs, keep(name, dot ? (size_t)(dot - name) : strlen(name))));
    }
    reports(module("src", "history"));
    const char *parts[] = {"qbit/state", "glean/step", "glean/protocol", "glean/speak"};
    for (int i = 2; i < 4; i++) reports(module("src", parts[i]));
    build_library(lock);
    // the machine: its page and its bank are the files of qbit and pbit, and its cursor is printed from its own glean program by the language just checked
    const J *machine = at(law, "machine"), *hardware = at(machine, "hardware");
    if (!is(hardware, J_ARR) || !str(at(machine, "cursor"))) die("architecture-lock.json does not say law.machine");
    for (size_t i = 0; i < hardware->len; i++) {
        const J *h = hardware->v[i]; char *is_ = sha_file(str(at(h, "file")));
        if (!is_ || strcmp(is_, str(at(h, "sha256")))) die("%s is not %s of %s at %.7s", str(at(h, "file")), str(at(h, "at")), str(at(h, "from")), str(at(h, "commit")));
    }
    char *cursor = slurp(str(at(machine, "cursor")), NULL); if (!cursor) die("%s is not here", str(at(machine, "cursor")));
    char *spoken = say("%s\ndef main : IO Unit := glean.speak \"\" %s [%s.c]\n", cursor, str(at(machine, "world")), str(at(machine, "law")));
    spit_text(at_path(build, "program.setup.json"), "{\"name\": \"program\", \"isModule\": false, \"imports\": [{\"module\": \"glean.speak\", \"importAll\": false, \"isExported\": true, \"isMeta\": false}], "
              "\"importArts\": {}, \"dynlibs\": [], \"plugins\": [], \"options\": {}}\n");
    Ran printed = run(ARGV(lean, "-DwarningAsError=true", say("--setup=%s", at_path(build, "program.setup.json")), "--stdin", "--run", (char *)str(at(machine, "cursor"))), (How){.input = spoken, .input_n = strlen(spoken)});
    if (printed.code || !strstr(printed.out, "_back(")) die("%s%s\nthe cursor of the machine was not printed", printed.out, printed.err);
    spit(at_path(build, "glean_machine.inc"), printed.out, printed.out_n);
    // The source reader is checked and printed by the same seed as the machine.
    // The file adapter calls the generated forward and inverse laws directly.
    char *reader = program_text("compiler");
    if (!reader) die("cannot read the compiler laws");
    char *io = say("%s\nglean_last%% def main : IO Unit := glean.speak \"\" source_frame [source_piece.c, source_product.c]"
                   " *> glean.speak \"\" source_scan [scan_state.c, scan_cell.c, scan_end.c]"
                   " *> glean.speak \"\" source_wire [source_byte.c]\n", reader);
    Ran printed_io = run(ARGV(lean, "-DwarningAsError=true", say("--setup=%s", at_path(build, "program.setup.json")),
                              "--stdin", "--run", "compiler"), (How){.input = io, .input_n = strlen(io)});
    if (printed_io.code || !strstr(printed_io.out, "source_byte_back("))
        die("%s%s\nthe source reader was not printed", printed_io.out, printed_io.err);
    spit(at_path(build, "reader.h"), printed_io.out, printed_io.out_n);
    List required = words_of(at(spec, "required_theorems")), more = words_of(at(law, "required_theorems")), missing = {0};
    for (size_t i = 0; i < more.n; i++) push(&required, more.v[i]);
    for (size_t i = 0; i < required.n; i++) if (!has(&seen, required.v[i]) && !has(&missing, required.v[i])) push(&missing, required.v[i]);
    if (missing.n) { sort(&missing); die("missing axiom reports: %s", join(&missing, ", ")); }
    List symbols = words_of(at(lock, "mandatory_generated_symbols")); char *model = slurp(at_path(c, "model.c"), NULL);
    for (size_t i = 0; i < symbols.n; i++) if (!model || !strstr(model, symbols.v[i])) die("missing generated symbol: %s", symbols.v[i]);
    printf("%zu axiom reports checked\n", seen.n); fflush(stdout);

    worker(prefix, at_path(build, "worker.lean"));
    module(build, "worker");
    module("src", "glean");
    const char *subs[] = {"include", "share", "src"};
    for (int i = 0; i < 3; i++) relink(at_path(prefix, subs[i]), at_path(out, subs[i]));
    // the language stands in the toolchain's own library. a law needs nothing but its import
    if (is_link(at_path(out, "lib"))) unlink(at_path(out, "lib"));
    mkdirs(at_path(out, "lib/lean/glean")); mkdirs(at_path(out, "lib/lean/qbit"));
    List libs = listdir(at_path(prefix, "lib")), leans = listdir(at_path(prefix, "lib/lean")), bins = listdir(at_path(prefix, "bin"));
    for (size_t i = 0; i < libs.n; i++) if (strcmp(libs.v[i], "lean")) relink(say("%s/lib/%s", prefix, libs.v[i]), say("%s/lib/%s", out, libs.v[i]));
    for (size_t i = 0; i < leans.n; i++) relink(say("%s/lib/lean/%s", prefix, leans.v[i]), say("%s/lib/lean/%s", out, leans.v[i]));
    for (int i = 0; i < 4; i++) copy_file(say("%s/%s.olean", lib, parts[i]), say("%s/lib/lean/%s.olean", out, parts[i]));
    for (size_t i=0; i<LIBRARY_COUNT; i++)
        copy_file(say("%s/glean/lib_%s.olean",lib,libraries[i]), say("%s/lib/lean/glean/lib_%s.olean",out,libraries[i]));
    // what the printed c of a whole program stands on: the nest, and the cursor of the machine
    mkdirs(at_path(out, "lib/glean")); copy_file("src/glean/nest.h", at_path(out, "lib/glean/nest.h")); copy_file(at_path(build, "glean_machine.inc"), at_path(out, "lib/glean/glean_machine.inc"));
    for (size_t i = 0; i < bins.n; i++) {
        if (!strcmp(bins.v[i], "lean") || !strcmp(bins.v[i], "glean")) continue;
        char *from = say("%s/bin/%s", prefix, bins.v[i]), *to = say("%s/bin/%s", out, bins.v[i]);
        if (strcmp(bins.v[i], "lake")) relink(from, to); else { if (is_link(to)) unlink(to); copy_file(from, to); }
    }
    must(ARGV(leanc, "-O2", "-Dmain=glean_main", "-c", at_path(c, "glean.c"), "-o", at_path(build, "glean.o")));
    char *cc = getenv("CC") ? getenv("CC") : "cc";
    must(ARGV(cc, "-O2", say("-I%s", build), "-c", "src/main.c", "-o", at_path(build, "main.o")));
    must(ARGV(cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", say("-I%s", build), "-c", "tools/source.c", "-o", at_path(build, "source.o")));
    // the suite and the graph stand inside glean: one command checks a program, runs a folder through its phases and works a graph out
    must(ARGV(cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Dmain=glean_laws", "-c", "tools/law.c", "-o", at_path(build, "laws.o")));
    must(ARGV(cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Dmain=glean_graph", "-c", "tools/graph.c", "-o", at_path(build, "graph.o")));
    must(ARGV(cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Isrc", say("-I%s", build), "-c", "src/machine.c", "-o", at_path(build, "machine.o")));
    must(ARGV(cc, "-O2", "-c", "src/qbit/boundary.c", "-o", at_path(build, "boundary.o")));
    must(ARGV(cc, "-O2", "-c", "src/pbit/pbit_core.c", "-o", at_path(build, "pbit_core.o")));
#ifdef __APPLE__
    const char *here = "@executable_path";
#else
    const char *here = "$ORIGIN";
#endif
    // the shared libraries are named after what needs them. on linux the driver names only lake's, which the linker drops as unasked for, so lean's own are named here
    List link = {0}; const char *units[] = {"worker", "history", "model", "cavity_core", "jolt_spec", "intent_header"};
    push(&link, leanc); push(&link, "-O2"); push(&link, "src/prefix.c"); push(&link, at_path(build, "main.o")); push(&link, at_path(build, "glean.o")); push(&link, at_path(build, "laws.o")); push(&link, at_path(build, "graph.o"));
    push(&link, at_path(build, "source.o"));
    push(&link, at_path(build, "machine.o")); push(&link, at_path(build, "boundary.o")); push(&link, at_path(build, "pbit_core.o"));
    for (int i = 0; i < 6; i++) push(&link, say("%s/%s.c", c, units[i]));
    push(&link, "-leanshared");
#ifndef __APPLE__
    push(&link, "-Wl,--no-as-needed"); push(&link, "-lleanshared"); push(&link, "-lleanshared_1"); push(&link, "-lleanshared_2"); push(&link, "-lInit_shared");
#endif
    push(&link, say("-Wl,-rpath,%s/../lib", here)); push(&link, say("-Wl,-rpath,%s/../lib/lean", here)); push(&link, "-o"); push(&link, at_path(out, "bin/glean")); push(&link, NULL);
    must(link.v);
    relink("glean", at_path(out, "bin/lean"));
    must(ARGV(at_path(out, "bin/glean"), "--glean-version"));
    return 0;
}
