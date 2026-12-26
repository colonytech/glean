// graph GRAPH.json [--write FILE.md] [--only ID,ID] [--refuses]: what a graph has done is worked out here and written nowhere.
//
// a node says what it does, what it needs, which theorems it stands on, what it erases at the boundary, what is measured of
// it, and its gate. it has no place to say that it is done, and a graph that gives it one is refused. this tool takes every
// gate in the order the needs give. a node passes when its gate passes and everything it needs has passed.
//
// gates
//     seal      a law file gives its seal: a closed world, with nothing in it that glean did not print
//     printed   a file is, byte for byte, what glean prints from a law today
//     theorem   a lean file checks, and every name asked for reports its axioms, all of them allowed
//     run       make, or a program of the repository, comes back with 0 and says a line that matches
//     wasm      a module takes nothing in, gives out only what is listed, keeps its memory fixed and stays within its bytes
//     only      the files a pattern finds are exactly the files listed
//     absent    a pattern finds no file, or the words are in none of the files
//     pinned    a file has the digest written beside it
//
// a gate may be a list of gates, and then all of them have to pass. --refuses turns the answer round: it comes back with 0
// when the graph is refused.
#include "tool.h"

static const char *NODE[] = {"id", "of", "does", "needs", "by", "erases", "measures", "gate", NULL};
static const char *GRAPH[] = {"schema", "name", "says", "theorems", "nodes", NULL};
static const char *AXIOMS[] = {"propext", "Classical.choice", "Quot.sound", NULL};
static const char *KINDS[] = {"seal", "printed", "theorem", "run", "wasm", "only", "absent", "pinned", NULL};
static const char *SEAL_KEYS[] = {"glean", "world", "closed", "registers", "fns", "laws", "foreign", NULL};
static const char *TYPED[] = {"-c", "-e", "--eval", "-p", "--print", NULL};

static int turned = 0;               // --refuses
static const char *taking = NULL;    // the node whose gate is being taken, once the graph has been read
static const char *root, *glean;

static void refused(const char *f, ...) {
    va_list a; va_start(a, f); printf("refused: "); if (taking) printf("%s: ", taking); vprintf(f, a); va_end(a); printf("\n");
    exit(taking ? 2 : turned ? 0 : 2);
}
static int among(const char **set, const char *s) { for (; *set; set++) if (!strcmp(*set, s)) return 1; return 0; }
static int blank(const char *s) { if (!s) return 1; while (*s) if (!isspace((unsigned char)*s++)) return 0; return 1; }
static int truthy(const J *j) { return j && (j->k == J_TRUE || (j->k == J_NUM && j->num != 0) || (j->k == J_STR && *j->s) || ((j->k == J_ARR || j->k == J_OBJ) && j->len)); }
static List texts(const J *j) { List l = {0}; if (is(j, J_ARR)) for (size_t i = 0; i < j->len; i++) if (str(j->v[i])) push(&l, j->v[i]->s); return l; }
static int all_text(const J *j) { if (!is(j, J_ARR) || !j->len) return 0; for (size_t i = 0; i < j->len; i++) if (!str(j->v[i]) || !*j->v[i]->s) return 0; return 1; }
static char *under(const char *rel) { return rel[0] == '/' ? copy_of(rel) : at_path(root, rel); }
static char *cut(const char *s, size_t most) { return head(s, most); }

static void lawful(const J *g) {     // a gate is one a tool can take, or the graph is refused
    if (is(g, J_ARR)) {
        if (!g->len) refused("a gate list cannot be empty");
        for (size_t i = 0; i < g->len; i++) lawful(g->v[i]);
        return;
    }
    if (!is(g, J_OBJ) || !g->len) refused("a gate is one of seal, printed, theorem, run, wasm, only, absent, pinned");
    const char *kind = g->key[0];
    if (!among(KINDS, kind)) refused("%s is not a gate", kind);
    if (!strcmp(kind, "theorem")) {
        if (blank(str(at(g, "theorem")))) refused("theorem gate requires a theorem file");
        const J *names = at(g, "names"); int ok = is(names, J_ARR) && names->len;
        for (size_t i = 0; ok && i < names->len; i++) ok = !blank(str(names->v[i]));
        if (!ok) refused("theorem gate requires a non-empty list of theorem names");
    } else if (!strcmp(kind, "pinned")) {
        const J *pinned = at(g, "pinned");
        if (!is(pinned, J_OBJ) || !pinned->len) refused("pinned gate requires a non-empty mapping of files to digests");
        for (size_t i = 0; i < pinned->len; i++) {
            const char *v = str(pinned->v[i]); int ok = !blank(pinned->key[i]) && v && strlen(v) == 64 && strspn(v, "0123456789abcdef") == 64;
            if (!ok) refused("pinned gate requires a 64-hex sha256 digest for %s", pinned->key[i]);
        }
    } else if (!strcmp(kind, "absent")) {
        const J *absent = at(g, "absent"), *in = at(g, "in");
        if (in) { if (!is(in, J_ARR) || !in->len || !str(absent) || !*absent->s) refused("absent-in gate requires non-empty pattern and file list"); }
        else if (!is(absent, J_ARR) || !absent->len) refused("absent gate requires a non-empty list of patterns");
    } else if (!strcmp(kind, "only")) {
        const J *files = at(g, "files");
        if (!is(files, J_ARR) || !files->len) refused("only gate requires a non-empty list of expected files");
    } else if (!strcmp(kind, "run")) {
        if (!all_text(at(g, "run"))) refused("run gate requires a non-empty command");
        if (!str(at(g, "says")) || !*at(g, "says")->s) refused("run gate requires a non-empty says pattern");
    } else if (!strcmp(kind, "seal")) {
        if (blank(str(at(g, "seal")))) refused("seal gate requires a law file");
    } else if (!strcmp(kind, "printed")) {
        if (blank(str(at(g, "printed"))) || blank(str(at(g, "from")))) refused("printed gate requires printed and from paths");
    } else if (!strcmp(kind, "wasm")) {
        if (blank(str(at(g, "wasm"))) || !is_whole(at(g, "bytes")) || at(g, "bytes")->i <= 0) refused("wasm gate requires a wasm path and positive byte limit");
    }
}

static Ran call(char *const argv[]) { return run(argv, (How){.cwd = root, .seconds = 3600}); }
static char *both(Ran p) { return say("%s%s", p.out, p.err); }

// ---- the gates. each gives whether it passed and what it said

typedef struct { const char *law; const J *seal; char *refusal; } Sealed;
static Sealed *sealed; static size_t seals;

static int gate_seal(const J *g, char **said) {
    const char *name = str(at(g, "seal")); char *law = under(name);
    if (!is_there(law)) { *said = say("%s is not written", name); return 0; }
    Sealed *s = NULL;
    for (size_t i = 0; i < seals; i++) if (!strcmp(sealed[i].law, law)) s = &sealed[i];
    if (!s) {
        sealed = realloc(sealed, (seals + 1) * sizeof *sealed); if (!sealed) die("out of memory");
        s = &sealed[seals++]; *s = (Sealed){law, NULL, NULL};
        Ran p = call(ARGV((char *)glean, "--seal", law));
        if (p.code || blank(p.out)) {
            List l = lines(strip(both(p)));
            s->refusal = l.n ? l.v[l.n - 1] : say("exit %d", p.code);
        } else {
            const char *why; const J *j = json(p.out, &why);
            if (!j) s->refusal = say("invalid seal json: %s", why);
            else {
                List missing = {0};
                if (!is(j, J_OBJ)) push(&missing, "object"); else for (const char **k = SEAL_KEYS; *k; k++) if (!at(j, *k)) push(&missing, (char *)*k);
                sort(&missing);
                const J *laws = at(j, "laws");
                if (missing.n) s->refusal = say("incomplete seal report, missing %s", join(&missing, ", "));
                else if (!str(at(j, "world")) || !*at(j, "world")->s || !(is(at(j, "closed"), J_TRUE) || is(at(j, "closed"), J_FALSE)) || !is(at(j, "registers"), J_ARR)
                         || !is(at(j, "fns"), J_ARR) || !is(laws, J_ARR) || !is(at(j, "foreign"), J_ARR) || !laws->len) s->refusal = "incomplete or malformed seal fields";
                else s->seal = j;
            }
        }
    }
    if (s->refusal) { *said = say("%s is refused: %s", name, cut(s->refusal, 140)); return 0; }
    const J *j = s->seal, *laws = at(j, "laws"); List names = {0}, missing = {0}, fns = texts(at(j, "fns")), want = texts(at(g, "laws")), want_fns = texts(at(g, "fns"));
    long long rungs = 0;
    for (size_t i = 0; i < laws->len; i++) {
        const char *n = str(at(laws->v[i], "name"));
        if (!n || !*n) { *said = say("%s has malformed law entries in seal report", name); return 0; }
        push(&names, (char *)n);
        if (is(at(laws->v[i], "rungs"), J_NUM)) rungs += at(laws->v[i], "rungs")->i;
    }
    for (size_t i = 0; i < want.n; i++) if (!has(&names, want.v[i])) push(&missing, want.v[i]);
    for (size_t i = 0; i < want_fns.n; i++) if (!has(&fns, want_fns.v[i])) push(&missing, want_fns.v[i]);
    int nested_ok = 1;
    if (truthy(at(g, "nested")) || truthy(at(j, "nested"))) { const J *cb = at(j, "cursor_bytes"); nested_ok = is(at(j, "nested"), J_TRUE) && is_whole(cb) && cb->i > 0 && cb->i <= 4096; }
    int closed = is(at(j, "closed"), J_TRUE);
    long long asked = is(at(g, "rungs"), J_NUM) ? at(g, "rungs")->i : 0;
    int ok = closed && !at(j, "foreign")->len && names.n && !missing.n && rungs >= asked && nested_ok;
    Buf b = {0};
    addf(&b, "%s: %s, %zu registers, %zu laws, %lld crossings, %zu from outside, source %.12s", at(j, "world")->s, closed ? "closed" : "open", at(j, "registers")->len, names.n, rungs, at(j, "foreign")->len, sha_file(law));
    if (!nested_ok) add(&b, ", invalid nested cursor report");
    if (missing.n) addf(&b, ", without %s", join(&missing, ", "));
    *said = b.s; return ok;
}

static int gate_printed(const J *g, char **said) {
    const char *printed = str(at(g, "printed")), *from = str(at(g, "from")); char *there = under(printed);
    Ran p = call(ARGV((char *)glean, "--law", under(from)));
    size_t n; char *text = slurp(there, &n);
    if (p.code || !p.out_n || !text) { *said = say("%s is not printed from %s", printed, from); return 0; }
    int ok = n == p.out_n && !memcmp(text, p.out, n);
    *said = say("%s %s what %s prints, %.12s", printed, ok ? "is" : "is not", from, sha_of(text, n)); return ok;
}

static int gate_theorem(const J *g, char **said) {
    const char *file = str(at(g, "theorem")); List names = texts(at(g, "names"));
    Ran p = call(ARGV((char *)glean, under(file)));
    List l = lines(both(p)), seen = {0}, axioms = {0}, conflicts = {0}, bad = {0};
    for (size_t i = 0; i < l.n; i++) {
        const char *line = l.v[i]; if (line[0] != '\'') continue;
        const char *q = strchr(line + 1, '\''); if (!q || q == line + 1) continue;
        char *name = keep(line + 1, (size_t)(q - line - 1)), *ax = NULL; const char *after = q + 1, *close;
        if (starts(after, " depends on axioms: [") && (close = strchr(after + 21, ']')) && blank(close + 1)) {
            List parts = {0}; char *copy = keep(after + 21, (size_t)(close - after - 21));
            for (char *t = strtok(copy, ","); t; t = strtok(NULL, ",")) { char *x = strip(t); if (*x && !has(&parts, x)) push(&parts, x); }
            sort(&parts); ax = join(&parts, ",");
        } else if (starts(after, " does not depend on any axioms") && blank(after + 30)) ax = "";
        else if (starts(after, " depends on axioms:")) { if (!has(&conflicts, name)) push(&conflicts, name); continue; }
        else continue;
        size_t at_ = 0; for (; at_ < seen.n; at_++) if (!strcmp(seen.v[at_], name)) break;
        if (at_ < seen.n) { if (strcmp(axioms.v[at_], ax) && !has(&conflicts, name)) push(&conflicts, name); axioms.v[at_] = ax; }
        else { push(&seen, name); push(&axioms, ax); }
    }
    if (conflicts.n) { sort(&conflicts); *said = say("conflicting or malformed axiom reports for %s in %s", join(&conflicts, ", "), file); return 0; }
    for (size_t i = 0; i < names.n; i++) {
        size_t at_ = 0; for (; at_ < seen.n; at_++) if (!strcmp(seen.v[at_], names.v[i])) break;
        int fine = at_ < seen.n;
        if (fine) { char *copy = copy_of(axioms.v[at_]); for (char *t = strtok(copy, ","); t; t = strtok(NULL, ",")) if (!among(AXIOMS, t)) fine = 0; }
        if (!fine) push(&bad, names.v[i]);
    }
    Buf b = {0}; addf(&b, "%zu of %zu theorems of %s stand on allowed axioms", names.n - bad.n, names.n, file);
    if (bad.n) addf(&b, ", without %s", join(&bad, ", "));
    *said = b.s; return !p.code && names.n && !bad.n;
}

static int gate_run(const J *g, char **said) {
    List argv = texts(at(g, "run")); const char *says = str(at(g, "says"));
    int make = !strcmp(argv.v[0], "make"); char *program = argv.v[0];
    if (!make) {
        char *inside = realpath(under(argv.v[0]), NULL), *home = say("%s/", root);
        if (!inside || !is_file(inside) || !starts(inside, home)) refused("%s is not a program of this repository", argv.v[0]);
        program = inside;
    }
    for (size_t i = 1; i < argv.n; i++) if (among(TYPED, argv.v[i])) refused("a gate runs a program that is written down, and nothing typed in its place");
    const char *why; Re *re = pattern(says, 0, &why);
    if (!re) refused("%s is not a pattern this reads: %s", says, why);
    List command = {0}; push(&command, program); for (size_t i = 1; i < argv.n; i++) push(&command, argv.v[i]); push(&command, NULL);
    Ran p = call(command.v);
    List l = lines(both(p)); const char *line = NULL;
    for (size_t i = 0; i < l.n && !line; i++) if (matches(re, l.v[i])) line = l.v[i];
    *said = cut(strip(line ? line : say("%s did not say %s", join(&argv, " "), says)), 160);
    return !p.code && line;
}

static size_t leb(const unsigned char *b, size_t n, size_t *i, int *ok) {
    size_t x = 0; int s = 0;
    for (;;) { if (*i >= n || s > 63) { *ok = 0; return 0; } unsigned char c = b[(*i)++]; x |= (size_t)(c & 127) << s; s += 7; if (c < 128) return x; }
}
static int gate_wasm(const J *g, char **said) {
    const char *where = str(at(g, "wasm")); List got = found(root, where);
    if (got.n != 1) { *said = say("%s finds %zu modules", where, got.n); return 0; }
    size_t n; unsigned char *b = (unsigned char *)slurp(under(got.v[0]), &n);
    if (!b || n < 8 || memcmp(b, "\0asm\1\0\0\0", 8)) { *said = "wasm: not a module"; return 0; }
    size_t i = 8, takes = 0, low = 0, high = 0; int ok = 1, memory = 0, bound = 0; List gives = {0};
    while (ok && i < n) {
        unsigned char kind = b[i++]; size_t size = leb(b, n, &i, &ok), end = i + size, j = i;
        if (!ok || end > n) { ok = 0; break; }
        if (kind == 2) takes = leb(b, n, &j, &ok);
        else if (kind == 5) { if (leb(b, n, &j, &ok)) { unsigned char flag = b[j++]; low = leb(b, n, &j, &ok); memory = 1; bound = flag & 1; if (bound) high = leb(b, n, &j, &ok); } }
        else if (kind == 7) { size_t k = leb(b, n, &j, &ok); for (size_t x = 0; ok && x < k; x++) { size_t len = leb(b, n, &j, &ok); if (j + len + 1 > n) { ok = 0; break; } push(&gives, keep((char *)b + j, len)); j += len + 1; leb(b, n, &j, &ok); } }
        i = end;
    }
    if (!ok) { *said = "wasm: the module ends early"; return 0; }
    List listed = texts(at(g, "gives")), extra = {0};
    if (at(g, "gives")) for (size_t x = 0; x < gives.n; x++) if (!has(&listed, gives.v[x])) push(&extra, gives.v[x]);
    int fixed = memory && bound && low == high; long long most = at(g, "bytes")->i;
    Buf s = {0}; addf(&s, "%s bytes of %s, takes %zu in, gives %zu out", commas((long long)n), commas(most), takes, gives.n);
    if (extra.n) addf(&s, " and %s unlisted", join(&extra, ", "));
    if (fixed) addf(&s, ", memory fixed at %zu pages", low); else add(&s, ", memory not fixed");
    *said = s.s; return !takes && !extra.n && fixed && (long long)n <= most;
}

static List files_of(const J *patterns) {
    List out = {0}, each = texts(patterns);
    for (size_t i = 0; i < each.n; i++) { List got = found(root, each.v[i]); for (size_t k = 0; k < got.n; k++) push(&out, got.v[k]); }
    return out;
}
static int gate_only(const J *g, char **said) {
    const char *where = str(at(g, "only")); if (!where) { *said = "only: no pattern"; return 0; }
    List all = found(root, where), got = {0}, want = texts(at(g, "files")), other = {0};
    for (size_t i = 0; i < all.n; i++) if (is_file(under(all.v[i]))) push(&got, all.v[i]);
    sort(&want);
    int ok = got.n == want.n; for (size_t i = 0; ok && i < got.n; i++) ok = !strcmp(got.v[i], want.v[i]);
    for (size_t i = 0; i < got.n; i++) if (!has(&want, got.v[i]) && !has(&other, got.v[i])) push(&other, got.v[i]);
    for (size_t i = 0; i < want.n; i++) if (!has(&got, want.v[i]) && !has(&other, want.v[i])) push(&other, want.v[i]);
    sort(&other);
    *said = ok ? say("%s finds %zu files", where, got.n) : say("%s finds %zu files, differing in %s", where, got.n, cut(join(&other, ", "), 120));
    return ok;
}
static int gate_absent(const J *g, char **said) {
    const J *in = at(g, "in");
    if (in) {
        const char *words = str(at(g, "absent")), *why; Re *re = pattern(words, 0, &why);
        if (!re) refused("%s is not a pattern this reads: %s", words, why);
        List all = files_of(in), files = {0}, hit = {0};
        for (size_t i = 0; i < all.n; i++) if (is_file(under(all.v[i]))) push(&files, all.v[i]);
        for (size_t i = 0; i < files.n; i++) { size_t n; char *text = slurp(under(files.v[i]), &n); if (text && match_in(re, text, n, 0, NULL, NULL)) push(&hit, files.v[i]); }
        *said = hit.n ? say("%s is in %zu of %zu files: %s", words, hit.n, files.n, cut(join(&hit, ", "), 100)) : say("%s is in 0 of %zu files", words, files.n);
        return files.n && !hit.n;
    }
    List hit = files_of(at(g, "absent"));
    *said = hit.n ? say("%zu files that have to be gone: %s", hit.n, cut(join(&hit, ", "), 120)) : "0 files that have to be gone";
    return !hit.n;
}
static int gate_pinned(const J *g, char **said) {
    const J *pinned = at(g, "pinned"); List bad = {0};
    for (size_t i = 0; i < pinned->len; i++) { char *path = under(pinned->key[i]), *d = is_file(path) ? sha_file(path) : NULL; if (!d || strcmp(d, pinned->v[i]->s)) push(&bad, pinned->key[i]); }
    *said = bad.n ? say("%zu of %zu files are the ones pinned, not %s", pinned->len - bad.n, pinned->len, cut(join(&bad, ", "), 100)) : say("%zu of %zu files are the ones pinned", pinned->len, pinned->len);
    return !bad.n;
}
static int take(const J *g, char **said) {
    lawful(g);
    if (is(g, J_ARR)) {
        int ok = 1; List each = {0};
        for (size_t i = 0; i < g->len; i++) { char *one; if (!take(g->v[i], &one)) ok = 0; push(&each, one); }
        *said = join(&each, "; "); return ok;
    }
    const char *kind = g->key[0];
    return !strcmp(kind, "seal") ? gate_seal(g, said) : !strcmp(kind, "printed") ? gate_printed(g, said) : !strcmp(kind, "theorem") ? gate_theorem(g, said)
         : !strcmp(kind, "run") ? gate_run(g, said) : !strcmp(kind, "wasm") ? gate_wasm(g, said) : !strcmp(kind, "only") ? gate_only(g, said)
         : !strcmp(kind, "absent") ? gate_absent(g, said) : gate_pinned(g, said);
}

// ---- the graph read, and its nodes put in the order their needs give

static const J *read_graph(const char *path) {
    char *text = slurp(path, NULL); const char *why = "it is not there";
    const J *g = text ? json(text, &why) : NULL;
    if (!g) refused("cannot read graph: %s", why);
    if (!is(g, J_OBJ)) refused("graph root must be a json object");
    List extra = {0}; for (size_t i = 0; i < g->len; i++) if (!among(GRAPH, g->key[i])) push(&extra, g->key[i]);
    if (extra.n) { sort(&extra); refused("a graph has no place for %s", join(&extra, ", ")); }
    if (!str(at(g, "schema")) || strcmp(at(g, "schema")->s, "glean.graph.v1")) refused("the schema is glean.graph.v1");
    const J *theorems = at(g, "theorems"), *nodes = at(g, "nodes");
    if (!is(theorems, J_OBJ) || !theorems->len) refused("a graph requires a non-empty theorems map");
    if (!is(nodes, J_ARR) || !nodes->len) refused("a graph requires at least one node");
    List ids = {0};
    for (size_t i = 0; i < nodes->len; i++) {
        if (!is(nodes->v[i], J_OBJ)) refused("every node must be a json object");
        const char *id = str(at(nodes->v[i], "id"));
        if (blank(id)) refused("every node requires a non-empty string id");
        push(&ids, (char *)id);
    }
    for (size_t i = 0; i < ids.n; i++) for (size_t k = 0; k < ids.n; k++) if (k != i && !strcmp(ids.v[i], ids.v[k])) refused("two nodes are called %s", ids.v[i]);
    for (size_t i = 0; i < nodes->len; i++) {
        const J *n = nodes->v[i]; const char *id = ids.v[i]; List more = {0}, less = {0};
        for (size_t k = 0; k < n->len; k++) if (!among(NODE, n->key[k])) push(&more, n->key[k]);
        if (more.n) { sort(&more); refused("%s has no place for %s. what is done is worked out, and never written", id, join(&more, ", ")); }
        for (const char **k = NODE; *k; k++) if (strcmp(*k, "needs") && strcmp(*k, "measures") && !at(n, *k)) push(&less, (char *)*k);
        if (less.n) { sort(&less); refused("%s does not say its %s", id, join(&less, ", ")); }
        if (!str(at(n, "of")) || !str(at(n, "does")) || !str(at(n, "erases")) || (at(n, "measures") && !str(at(n, "measures")))) refused("%s says what it is of, does, erases and measures in words", id);
        const J *by = at(n, "by");
        if (!is(by, J_ARR) || !by->len) refused("%s must stand on at least one theorem", id);
        List needs = texts(at(n, "needs")), on = texts(by);
        for (size_t k = 0; k < needs.n; k++) if (!has(&ids, needs.v[k])) refused("%s needs %s, and there is no %s", id, needs.v[k], needs.v[k]);
        for (size_t k = 0; k < on.n; k++) if (!at(theorems, on.v[k])) refused("%s stands on %s, and the graph does not say what %s is", id, on.v[k], on.v[k]);
        lawful(at(n, "gate"));
    }
    return g;
}

static const J *nodes; static int *mark; static size_t *ordered, placed; static List trail;
static size_t index_of(const char *id) { for (size_t i = 0; i < nodes->len; i++) if (!strcmp(str(at(nodes->v[i], "id")), id)) return i; return 0; }
static void visit(size_t i) {
    const char *id = str(at(nodes->v[i], "id"));
    if (mark[i] == 1) { push(&trail, (char *)id); refused("%s: it goes round", join(&trail, " needs ")); }
    if (mark[i]) return;
    mark[i] = 1; push(&trail, (char *)id);
    List needs = texts(at(nodes->v[i], "needs"));
    for (size_t k = 0; k < needs.n; k++) visit(index_of(needs.v[k]));
    trail.n--; mark[i] = 2; ordered[placed++] = i;
}

typedef struct { const J *n; int pass; char *said; } Row;
static char *cell(const char *s) { return replaced(replaced(s, "|", "\\|"), "\n", " "); }
static const char *word(const J *n, const char *key) { const char *s = str(at(n, key)); return s ? s : ""; }

int main(int argc, char **argv) {
    const char *graph = NULL, *write = NULL; List only = {0}; int chosen = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--refuses")) turned = 1;
        else if (!starts(argv[i], "--") && ends(argv[i], ".json") && !graph) graph = argv[i];
    }
    if (!graph) { printf("refused: no graph json path given\n"); return 2; }
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--write")) {
            if (i + 1 >= argc || starts(argv[i + 1], "--")) { printf("refused: --write requires a destination path\n"); return 2; }
            write = argv[i + 1];
        } else if (!strcmp(argv[i], "--only")) {
            if (i + 1 >= argc || starts(argv[i + 1], "--")) { printf("refused: --only requires a comma-separated list of node ids\n"); return 2; }
            chosen = 1; const char *p = argv[i + 1];
            for (;;) {
                size_t n = strcspn(p, ","); char *id = strip(keep(p, n));
                if (!*id) { printf("refused: --only contains an empty node id\n"); return 2; }
                if (!has(&only, id)) push(&only, id);
                if (!p[n]) break;
                p += n + 1;
            }
        }
    }
    char *path = realpath(graph, NULL); if (!path) path = copy_of(graph);
    const J *g = read_graph(path); nodes = at(g, "nodes");
    mark = need(nodes->len * sizeof *mark); ordered = need(nodes->len * sizeof *ordered);
    for (size_t i = 0; i < nodes->len; i++) { trail.n = 0; visit(i); }
    if (chosen) {
        List unknown = {0};
        for (size_t i = 0; i < only.n; i++) { int known = 0; for (size_t k = 0; k < nodes->len; k++) known |= !strcmp(str(at(nodes->v[k], "id")), only.v[i]); if (!known) push(&unknown, only.v[i]); }
        if (unknown.n) { sort(&unknown); refused("unknown graph node(s) in --only: %s", join(&unknown, ", ")); }
    }
    if (turned) { printf("this graph is not refused\n"); return 1; }
    for (int grew = 1; chosen && grew; ) {      // what a chosen node needs is chosen with it
        grew = 0;
        for (size_t k = 0; k < nodes->len; k++) if (has(&only, (char *)str(at(nodes->v[k], "id")))) {
            List needs = texts(at(nodes->v[k], "needs"));
            for (size_t x = 0; x < needs.n; x++) if (!has(&only, needs.v[x])) { push(&only, needs.v[x]); grew = 1; }
        }
    }
    char *slash = strrchr(path, '/'); root = slash ? keep(path, (size_t)(slash - path)) : "."; if (!*root) root = "/";
    glean = getenv("GLEAN") ? getenv("GLEAN") : "glean";
    Row *rows = need(nodes->len * sizeof *rows); size_t n = 0, passed = 0; List stands = {0};
    for (size_t o = 0; o < placed; o++) {
        const J *node = nodes->v[ordered[o]]; const char *id = str(at(node, "id"));
        if (chosen && !has(&only, (char *)id)) continue;
        char *said; taking = id; int ok = take(at(node, "gate"), &said);
        List needs = texts(at(node, "needs")), lacking = {0};
        for (size_t k = 0; k < needs.n; k++) if (!has(&stands, needs.v[k])) push(&lacking, needs.v[k]);
        int pass = ok && !lacking.n; if (pass) { push(&stands, (char *)id); passed++; }
        char *tail = lacking.n ? say(" (needs %s)", join(&lacking, ", ")) : "";
        rows[n++] = (Row){node, pass, say("%s%s", said, tail)};
        printf("%-12s%-6s%s%s\n", id, pass ? "pass" : "open", cut(said, 150), tail); fflush(stdout);
    }
    taking = NULL;
    if (!n) { printf("refused: zero graph nodes checked\n"); return 2; }
    Buf told = {0}; add(&told, "[");
    for (size_t i = 0; i < n; i++) {
        add(&told, i ? ", [" : "["); json_string(&told, str(at(rows[i].n, "id"))); add(&told, ", "); json_string(&told, rows[i].pass ? "pass" : "open"); add(&told, ", "); json_string(&told, rows[i].said); add(&told, "]");
    }
    add(&told, "]");
    char *answers = sha_of(told.s, told.n), *source = sha_file(path);
    printf("%zu of %zu pass, graph %.12s, answers %.12s\n", passed, n, source, answers);
    if (write) {
        Buf out = {0}; const J *theorems = at(g, "theorems"); const char *name = strrchr(path, '/');
        addf(&out, "# %s\n\n%s\n\n", word(g, "name"), word(g, "says"));
        addf(&out, "%zu of %zu pass. printed by `tools/graph.c` from `%s` (%.12s), answers %.12s. no line of it is written by hand.\n\n", passed, n, name ? name + 1 : path, source, answers);
        add(&out, "## what it stands on\n\n| name | what it says |\n|---|---|\n");
        for (size_t i = 0; i < theorems->len; i++) addf(&out, "| %s | %s |\n", cell(theorems->key[i]), cell(str(theorems->v[i]) ? theorems->v[i]->s : ""));
        List parts = {0};
        for (size_t i = 0; i < n; i++) if (!has(&parts, (char *)word(rows[i].n, "of"))) push(&parts, (char *)word(rows[i].n, "of"));
        for (size_t p = 0; p < parts.n; p++) {
            size_t mine = 0, good = 0;
            for (size_t i = 0; i < n; i++) if (!strcmp(word(rows[i].n, "of"), parts.v[p])) { mine++; good += (size_t)rows[i].pass; }
            addf(&out, "\n## %s\n\n%zu of %zu pass.\n\n| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |\n|---|---|---|---|---|---|---|---|\n", parts.v[p], good, mine);
            for (size_t i = 0; i < n; i++) if (!strcmp(word(rows[i].n, "of"), parts.v[p])) {
                List needs = texts(at(rows[i].n, "needs")), by = texts(at(rows[i].n, "by"));
                addf(&out, "| %s | %s | %s | %s | %s | %s | %s | %s |\n", word(rows[i].n, "id"), cell(word(rows[i].n, "does")), cell(join(&needs, ", ")), cell(join(&by, ", ")),
                     cell(word(rows[i].n, "erases")), cell(word(rows[i].n, "measures")), cell(rows[i].said), rows[i].pass ? "pass" : "open");
            }
        }
        spit(write, out.s, out.n);
    }
    return passed == n ? 0 : 1;
}
