// paper PAPER [--subset] [--packages DIR] [--lean PATH] [--glean PATH] [--output FILE]
//
// clean builds of the abilitesophi v1.2.0 proof tree, compared. point it at the paper's lean directory after fetching its lake
// dependencies. only the package libraries enter LEAN_PATH. each run builds all 77 modules in an empty directory, three at a time
// in the order their imports give, and checks the axiom report. --subset hides four objects of one build, keeps the other 73,
// and rebuilds the four by lean and by glean.
#include "tool.h"

static const char *SOURCES[4] = {"Bias", "Switch", "Noise", "Double"};
static void require(int ok, const char *what) { if (!ok) die("paper: %s", what); }

typedef struct { double elapsed; List names; double *ms; List audit; char *report; } Built;

// the report of #print axioms, held to the list in Audit.lean: every name once, in order, on allowed axioms
static List audited(const char *src) {
    List names = {0}, seen = {0}, deps = {0}, text = lines(slurp(at_path(src, "Audit.lean"), NULL)), log = lines(slurp(at_path(src, "audit.log"), NULL));
    for (size_t i = 0; i < text.n; i++) if (starts(text.v[i], "#print axioms ")) { char *s = strip(text.v[i]); push(&names, copy_of(strrchr(s, ' ') + 1)); }
    for (size_t i = 0; i < log.n; i++) {
        char *line = strip(log.v[i]), *list = NULL; size_t n = strlen(line); const char *free_ = "' does not depend on any axioms", *bound = "' depends on axioms: [";
        if (line[0] != '\'') die("paper: unexpected lean output %s", line);
        if (ends(line, free_) && n > strlen(free_) + 1) push(&seen, keep(line + 1, n - strlen(free_) - 1));
        else {
            char *at_ = NULL; for (char *p = line; (p = strstr(p, bound)); p++) at_ = p;
            if (!at_ || at_ == line || line[n - 1] != ']' || strchr(at_ + strlen(bound), ']') != line + n - 1 || at_ + strlen(bound) == line + n - 1) die("paper: unexpected lean output %s", line);
            push(&seen, keep(line + 1, (size_t)(at_ - line - 1))); list = keep(at_ + strlen(bound), (size_t)(line + n - 1 - at_ - strlen(bound)));
            for (char *p = list; *p; ) { char *comma = strstr(p, ", "); size_t k = comma ? (size_t)(comma - p) : strlen(p); char *x = keep(p, k); if (!has(&deps, x)) push(&deps, x); p += comma ? k + 2 : k; }
        }
    }
    int ok = seen.n == names.n;
    for (size_t i = 0; ok && i < seen.n; i++) { ok = !strcmp(seen.v[i], names.v[i]); for (size_t k = 0; ok && k < i; k++) ok = strcmp(seen.v[i], seen.v[k]) != 0; }
    for (size_t i = 0; i < deps.n; i++) ok = ok && (!strcmp(deps.v[i], "propext") || !strcmp(deps.v[i], "Classical.choice") || !strcmp(deps.v[i], "Quot.sound"));
    sort(&deps);
    if (!ok) die("paper: review required for theorem list or dependencies %s", join(&deps, ", "));
    List out = {0}; push(&out, say("%zu distinct public declarations checked", seen.n)); push(&out, say("Axioms used across the list %s", join(&deps, ", ")));
    return out;
}
static const char **world(const char *path) { const char **env = need(3 * sizeof *env); env[0] = say("LEAN_PATH=%s", path); env[1] = "LEAN_SRC_PATH"; return env; }
static char *libraries(const char *packages) {
    List p = listdir(packages), libs = {0};
    for (size_t i = 0; i < p.n; i++) if (is_dir(at_path(packages, p.v[i]))) push(&libs, say("%s/%s/.lake/build/lib/lean", packages, p.v[i]));
    return join(&libs, ":");
}
static Built build(const char *compiler, const char *source, const char *packages, const char *work) {
    char *src = at_path(work, "paper"), *out = at_path(work, "objects"); const char *shown = strrchr(compiler, '/') ? strrchr(compiler, '/') + 1 : compiler;
    mkdirs(src); mkdirs(out);
    List all = listdir(source), names = {0};
    for (size_t i = 0; i < all.n; i++) if (ends(all.v[i], ".lean")) { copy_file(at_path(source, all.v[i]), at_path(src, all.v[i])); char *stem = keep(all.v[i], strlen(all.v[i]) - 5); if (strcmp(stem, "Audit")) push(&names, stem); }
    require(names.n == 77, "expected 77 modules plus Audit.lean");
    List *deps = need(names.n * sizeof *deps); int *state = need(names.n * sizeof *state); pid_t pid[3]; size_t job[3]; double began[3]; int running = 0; size_t done = 0;
    for (size_t i = 0; i < names.n; i++) {
        List text = lines(slurp(say("%s/%s.lean", src, names.v[i]), NULL));
        for (size_t k = 0; k < text.n; k++) if (starts(text.v[k], "import ")) { char *m = keep(text.v[k] + 7, strcspn(text.v[k] + 7, " \t")); if (has(&names, m) && !has(&deps[i], m)) push(&deps[i], m); }
    }
    const char **env = world(say("%s:%s", out, libraries(packages)));
    Built b = {0}; b.names = names; b.ms = need(names.n * sizeof *b.ms);
    double start = now_ms();
    while (done < names.n) {
        for (size_t i = 0; i < names.n && running < 3; i++) {
            if (state[i]) continue;
            int ready = 1; for (size_t k = 0; k < deps[i].n; k++) for (size_t x = 0; x < names.n; x++) if (!strcmp(names.v[x], deps[i].v[k]) && state[x] != 2) ready = 0;
            if (!ready) continue;
            fflush(NULL); pid_t p = fork(); if (p < 0) die("fork: %s", strerror(errno));
            if (!p) {
                if (chdir(src)) _exit(127);
                setenv("LEAN_PATH", env[0] + 10, 1); unsetenv("LEAN_SRC_PATH");
                execl(compiler, compiler, "-j2", "-DwarningAsError=true", "-o", say("%s/%s.olean", out, names.v[i]), say("%s.lean", names.v[i]), (char *)NULL); _exit(127);
            }
            pid[running] = p; job[running] = i; began[running++] = now_ms(); state[i] = 1;
        }
        require(running > 0, "unresolved module dependencies");
        int st; pid_t p; while ((p = wait(&st)) < 0 && errno == EINTR) {}
        for (int k = 0; k < running; k++) if (pid[k] == p) {
            if (!WIFEXITED(st) || WEXITSTATUS(st)) die("paper: %s could not compile %s", shown, names.v[job[k]]);
            state[job[k]] = 2; b.ms[job[k]] = now_ms() - began[k]; done++;
            printf("%s %zu %s %s\n", shown, done, names.v[job[k]], number(b.ms[job[k]], 2)); fflush(stdout);
            pid[k] = pid[running - 1]; job[k] = job[running - 1]; began[k] = began[running - 1]; running--; break;
        }
    }
    Ran r = run(ARGV((char *)compiler, "-DwarningAsError=true", "Audit.lean"), (How){.cwd = src, .env = env, .seconds = 180});
    if (r.code) die("paper: %s could not check Audit.lean\n%s%s", shown, r.out, r.err);
    spit(at_path(src, "audit.log"), r.out, r.out_n);
    b.report = r.out; b.audit = audited(src); b.elapsed = (now_ms() - start) / 1000;
    require(!strcmp(b.audit.v[0], "883 distinct public declarations checked"), b.audit.v[0]);
    printf("%s %s %s %s\n", shown, number(b.elapsed, 2), b.audit.v[0], b.audit.v[1]); fflush(stdout);
    return b;
}

int main(int argc, char **argv) {
    char *root = real("."); const char *paper = NULL, *packages = NULL, *lean = NULL, *glean = at_path(root, ".build/toolchain/bin/glean"), *output = NULL; int subset = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--subset")) subset = 1;
        else if (!strcmp(argv[i], "--packages") && i + 1 < argc) packages = argv[++i]; else if (!strcmp(argv[i], "--lean") && i + 1 < argc) lean = argv[++i];
        else if (!strcmp(argv[i], "--glean") && i + 1 < argc) glean = argv[++i]; else if (!strcmp(argv[i], "--output") && i + 1 < argc) output = argv[++i];
        else if (!paper && argv[i][0] != '-') paper = argv[i]; else die("paper PAPER [--subset] [--packages DIR] [--lean PATH] [--glean PATH] [--output FILE]");
    }
    require(paper != NULL, "point it at the paper's lean directory");
    char *source = real(paper), *pk = packages ? real(packages) : at_path(source, ".lake/packages");
    require(is_dir(pk), "fetch the paper dependencies first");
    char *l = real(lean ? lean : at_path(asked(ARGV("lean", "--print-prefix"), root), "bin/lean")), *g = real(glean);
    char *lv = asked(ARGV(l, "--version"), NULL), *gv = asked(ARGV(g, "--version"), NULL);
    require(!strcmp(lv, gv) && strstr(lv, "4.35.0,"), "expected matching lean 4.35.0 compilers");
    if (!output) output = at_path(root, subset ? ".build/subset.json" : ".build/paper.json");
    char *parent = copy_of(output), *slash = strrchr(parent, '/'); if (slash) *slash = 0; else parent = ".";
    mkdirs(parent);
    const int order[4] = {0, 1, 1, 0}; const char *key[2] = {"lean", "glean"}, *tool[2] = {l, g};
    Buf out = {0};
    if (!subset) {
        addf(&out, "{\n  \"lean\": "); json_string(&out, lv); add(&out, ",\n  \"glean\": "); json_string(&out, asked(ARGV(g, "--glean-version"), NULL));
        add(&out, ",\n  \"options\": [\"-j2\", \"-DwarningAsError=true\"],\n  \"workers\": 3,\n  \"modules\": 77,\n  \"order\": [\"lean\", \"glean\", \"glean\", \"lean\"],\n  \"runs\": [\n");
        char *reference = NULL;
        for (int i = 0; i < 4; i++) {
            char *work = tempdir(parent); Built b = build(tool[order[i]], source, pk, work); rmtree(work);
            if (!reference) reference = b.report;
            require(!strcmp(reference, b.report), "different declaration or axiom reports");
            addf(&out, "    {\"compiler\": \"%s\", \"elapsed_s\": %s, \"module_ms\": {", key[order[i]], number(b.elapsed, 2));
            for (size_t k = 0; k < b.names.n; k++) addf(&out, "%s\"%s\": %s", k ? ", " : "", b.names.v[k], number(b.ms[k], 2));
            add(&out, "}, \"audit\": ["); json_string(&out, b.audit.v[0]); add(&out, ", "); json_string(&out, b.audit.v[1]); addf(&out, "]}%s\n", i < 3 ? "," : "");
        }
        add(&out, "  ],\n  \"identical_audit_output\": true\n}\n");
    } else {
        char *work = tempdir(parent); Built b = build(l, source, pk, work);
        char *src = at_path(work, "paper"), *deps = at_path(work, "objects");
        for (int i = 0; i < 4; i++) unlink(say("%s/%s.olean", deps, SOURCES[i]));
        List left = listdir(deps); size_t objects = 0; for (size_t i = 0; i < left.n; i++) objects += (size_t)ends(left.v[i], ".olean");
        require(objects == 73, "expected 73 fixed modules");
        char *path = say("%s:%s", deps, libraries(pk)); double times[2][2]; int nth[2] = {0, 0};
        for (int i = 0; i < 4; i++) {
            int t = order[i]; char *dest = say("%s/%d", work, i); double began = now_ms(); Ran r;
            if (!t) { mkdirs(dest); for (int k = 0; k < 4; k++) { r = run(ARGV(l, "-o", say("%s/%s.olean", dest, SOURCES[k]), say("%s.lean", SOURCES[k])), (How){.cwd = src, .env = world(path), .seconds = 120}); require(!r.code, "lean could not rebuild a module"); } }
            else { r = run(ARGV(g, "--compile-batch", dest, "Bias.lean", "Switch.lean", "Noise.lean", "Double.lean"), (How){.cwd = src, .env = world(path), .seconds = 180}); require(!r.code, "glean could not rebuild the four"); }
            double elapsed = now_ms() - began; List made = listdir(dest); size_t n = 0;
            for (size_t k = 0; k < made.n; k++) if (ends(made.v[k], ".olean")) { n++; int known = 0; for (int x = 0; x < 4; x++) known |= !strncmp(made.v[k], SOURCES[x], strlen(SOURCES[x])) && strlen(made.v[k]) == strlen(SOURCES[x]) + 6; require(known, "wrong object set"); }
            require(n == 4, "wrong object set");
            r = run(ARGV(l, "-DwarningAsError=true", "Audit.lean"), (How){.cwd = src, .env = world(say("%s:%s", dest, path)), .seconds = 120});
            require(!r.code && !strcmp(r.out, b.report), "different declaration or axiom reports");
            printf("%s %s ms, identical audit\n", key[t], number(elapsed, 3)); fflush(stdout);
            times[t][nth[t]++] = elapsed;
        }
        double med[2] = {median(times[0], 2), median(times[1], 2)};
        add(&out, "{\n  \"sources\": [\"Bias.lean\", \"Switch.lean\", \"Noise.lean\", \"Double.lean\"],\n  \"order\": [\"lean\", \"glean\", \"glean\", \"lean\"],\n  \"unit\": \"ms\",\n  \"times\": {\"lean\": ");
        numbers(&out, times[0], 2, 3); add(&out, ", \"glean\": "); numbers(&out, times[1], 2, 3);
        addf(&out, "},\n  \"median_ms\": {\"lean\": %s, \"glean\": %s},\n  \"ratio\": %s,\n  \"identical_audit_output\": true\n}\n", number(med[0], 3), number(med[1], 3), number(med[0] / med[1], 2));
        printf("lean %s ms, glean %s ms, ratio %s\n", number(med[0], 3), number(med[1], 3), number(med[0] / med[1], 2));
        rmtree(work);
    }
    spit(output, out.s, out.n);
    return 0;
}
