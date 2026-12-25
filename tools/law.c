// law FOLDER [NAME...]: every law in the folder, through the eight phases in their order.
//
//     model      the law itself, written once and forward
//     proof      it loses nothing, checked by the kernel, and `returns` stands for it
//     native1-3  the c it prints, at -O3, at -O0 and with every number the theorem asks for looked at
//     retire     no way back is written by hand anywhere in the folder
//     positive   the three stand on one digest far out, and all of them come back to the bytes they left
//     witness    not one of the numbers was wrong
//
// a file whose name begins with refused holds laws that would lose something, laws that step out of a closed world and worlds
// that are not what they say. each has to be refused where it stands, in the words above it. a closed world also gives its
// seal, and the seal has to say that nothing in it was written anywhere else. names after the folder choose the files.
#include "tool.h"

static int bad, good;
static const char *SEAL_KEYS[] = {"glean", "world", "closed", "bytes", "registers", "lent", "fns", "laws", "foreign", NULL};

static void told(int ok, const char *what) {
    bad += !ok; good += !!ok;
    size_t wide = points(what);
    printf("%s%*s%s\n", what, wide < 92 ? (int)(92 - wide) : 0, "", ok ? "pass" : "FAIL"); fflush(stdout);
}
static int blank(const char *s) { while (*s) if (!isspace((unsigned char)*s++)) return 0; return 1; }
static int flag(const J *j, int k) { return j && j->k == k; }
static long long digits(const char *s) { s += strcspn(s, "0123456789"); return *s ? strtoll(s, NULL, 10) : -1; }

// the seal of a law, or nothing and the reason
static const J *seal_of(const char *glean, const char *law, char **why) {
    Ran p = run(ARGV((char *)glean, "--seal", (char *)law), (How){0});
    if (p.code || blank(p.out)) { char *all = strip(say("%s%s", p.out, p.err)); *why = *all ? all : say("exit %d with empty seal", p.code); return NULL; }
    const char *reason; const J *j = json(p.out, &reason);
    if (!j) { *why = say("invalid seal json: %s", reason); return NULL; }
    if (!is(j, J_OBJ)) { *why = "seal report is not a json object"; return NULL; }
    List missing = {0}; for (const char **k = SEAL_KEYS; *k; k++) if (!at(j, *k)) push(&missing, (char *)*k);
    if (missing.n) { sort(&missing); *why = say("incomplete seal report, missing %s", join(&missing, ", ")); return NULL; }
    const J *laws = at(j, "laws");
    if (!str(at(j, "world")) || !*at(j, "world")->s || !(flag(at(j, "closed"), J_TRUE) || flag(at(j, "closed"), J_FALSE)) || !is(at(j, "registers"), J_ARR) || !is(at(j, "lent"), J_ARR)
        || !is(at(j, "fns"), J_ARR) || !is(laws, J_ARR) || !is(at(j, "foreign"), J_ARR) || !laws->len) { *why = "incomplete or malformed seal fields"; return NULL; }
    for (size_t i = 0; i < laws->len; i++) if (!str(at(laws->v[i], "name")) || !*at(laws->v[i], "name")->s) { *why = "malformed law entry in seal report"; return NULL; }
    return j;
}

int main(int argc, char **argv) {
    if (argc < 2) die("law FOLDER [NAME...]");
    char *root = real("."), *folder = real(argv[1]), *out = at_path(root, ".build/law");
    const char *glean = getenv("GLEAN") ? getenv("GLEAN") : at_path(root, ".build/toolchain/bin/glean"), *cc = getenv("CC") ? getenv("CC") : "cc";
    const char *shown = strrchr(folder, '/') ? strrchr(folder, '/') + 1 : folder;
    mkdirs(out);
    Re *nested = own("^world\\s+\\w+\\s+nested\\s+where\\b", 1), *closed = own("^world\\s+\\w+\\s+closed\\s+where\\b", 1), *back = own("^static [^\\n]*_back\\(", 1);
    Re *witness = own("^(\\d+) numbers were asked for and (\\d+) of them were wrong$", 1), *none_wrong = own("^(\\d+) numbers were asked for and 0 of them were wrong$", 1);
    List all = listdir(folder), laws = {0};
    for (size_t i = 0; i < all.n; i++) if (ends(all.v[i], ".glean")) push(&laws, all.v[i]);
    if (!laws.n) told(0, say("no glean file found in %s", shown));
    int names = argc - 2, matched = 0, *hits = need(sizeof *hits * (size_t)(names + 1));
    for (size_t f = 0; f < laws.n; f++) {
        char *stem = keep(laws.v[f], strlen(laws.v[f]) - 6), *law = at_path(folder, laws.v[f]);
        if (names) { int any = 0; for (int k = 0; k < names; k++) if (starts(stem, argv[k + 2])) { hits[k]++; any = 1; } if (!any) continue; }
        matched++;
        if (starts(laws.v[f], "refused")) {
            char *source = slurp(law, NULL); List text = lines(source ? source : ""); size_t dues = 0;
            Ran p = run(ARGV((char *)glean, "--json", law), (How){0});
            for (size_t n = 2; n <= text.n; n++) if ((starts(text.v[n - 1], "law ") || starts(text.v[n - 1], "world ")) && starts(text.v[n - 2], "-- ")) dues++;
            if (!dues) { told(0, say("%s: refused file declares no expected error lines", stem)); continue; }
            if (!p.code) { told(0, say("%s: refused file exited 0 unexpectedly", stem)); continue; }
            List rows = lines(p.out), said = {0}; const char *wrong = NULL; size_t read = 0;
            long long *where = need(sizeof *where * (rows.n + 1));
            for (size_t i = 0; i < rows.n && !wrong; i++) {
                if (blank(rows.v[i])) continue;
                const char *reason; const J *r = json(rows.v[i], &reason);
                if (!r) { wrong = say("incomplete diagnostic json (%s)", reason); break; }
                read++;
                if (!is(r, J_OBJ) || !at(r, "severity") || !str(at(r, "severity")) || strcmp(at(r, "severity")->s, "error")) continue;
                const J *pos = at(r, "pos");
                if (!is(pos, J_OBJ) || !at(pos, "line") || !at(r, "data")) { wrong = "error row missing pos.line or data"; break; }
                size_t k = 0; for (; k < said.n; k++) if (where[k] == at(pos, "line")->i) break;
                char *data = str(at(r, "data")) ? at(r, "data")->s : "";
                if (k < said.n) said.v[k] = data; else { where[said.n] = at(pos, "line")->i; push(&said, data); }
            }
            if (!wrong && !read) wrong = "incomplete diagnostic json (empty output)";
            if (wrong) { told(0, say("%s: %s", stem, wrong)); continue; }
            for (size_t n = 2; n <= text.n; n++) if ((starts(text.v[n - 1], "law ") || starts(text.v[n - 1], "world ")) && starts(text.v[n - 2], "-- ")) {
                const char *words = text.v[n - 2] + 3, *got = "", *second = text.v[n - 1] + strcspn(text.v[n - 1], " (");
                for (size_t k = 0; k < said.n; k++) if (where[k] == (long long)n) got = said.v[k];
                if (*second) second++;
                told(strstr(got, words) != NULL, say("%s %s: %s", stem, keep(second, strcspn(second, " (")), words));
            }
            told(said.n == dues, "and nothing else is said");
            continue;
        }
        double t = now_ms();
        Ran p = run(ARGV((char *)glean, "--law", law), (How){0});
        t = (now_ms() - t) / 1000;
        int printed = !p.code && !blank(p.out);
        told(printed, say("%s: it loses nothing, checked and printed in %.2f s", stem, t));
        if (!printed) { printf("%s%s\n", p.out, p.err); continue; }
        spit(say("%s/%s.inc", out, stem), p.out, p.out_n);
        char *source = slurp(law, NULL), *c = say("%s/%s.c", folder, stem), *hand = slurp(c, NULL);
        int says_nested = matches(nested, source), says_closed = matches(closed, source);
        if (hand) {
            told(!matches(back, hand), say("%s: no way back is written by hand", stem));
            const char *build[3] = {"o3", "o0", "true"}; char *digest[3] = {NULL, NULL, NULL}; int built = 1;
            for (int b = 0; b < 3 && built; b++) {
                char *exe = say("%s/%s-%s", out, stem, build[b]);
                Ran made = b == 2 ? run(ARGV((char *)cc, "-O2", "-DGLEAN_TRUE", "-std=c11", "-Wall", "-Wextra", "-Werror", "-I", out, "-I", folder, c, "-o", exe, "-lm"), (How){0})
                                  : run(ARGV((char *)cc, b ? "-O0" : "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-I", out, "-I", folder, c, "-o", exe, "-lm"), (How){0});
                if (made.code) { told(0, say("%s: %s failed to compile", stem, build[b])); printf("%s%s\n", made.out, made.err); built = 0; break; }
                Ran r = run(ARGV(exe), (How){0});
                digest[b] = strip(r.out);
                if (b == 2) { char *err = strip(r.err); told(!r.code && finds(witness, r.err) == 1 && finds(none_wrong, r.err) == 1, say("%s: %s", stem, *err ? err : "missing witness report")); }
                else if (r.code) { told(0, say("%s: %s did not come back", stem, build[b])); built = 0; }
            }
            if (built) told(digest[2] && !strcmp(digest[0], digest[1]) && !strcmp(digest[1], digest[2]) && *digest[0] && ends(digest[0], "returned"), say("%s: %s, one digest on three builds", stem, digest[0]));
        }
        char *why; const J *seal = seal_of(glean, law, &why);
        if (!seal) { told(0, say("%s: seal failed (%s)", stem, head(why, 80))); continue; }
        const J *registers = at(seal, "registers"); int is_closed = flag(at(seal, "closed"), J_TRUE), none_foreign = !at(seal, "foreign")->len;
        if (says_nested) {
            const J *nest = at(seal, "nest"); long long size = 0; size_t held = 0, reached = 0; int direct = 1;
            for (size_t i = 0; i < registers->len; i++) {
                const J *r = registers->v[i], *laid = at(r, "laid"); const char *name = str(at(r, "name")), *type = str(at(r, "type")); int of_nest = 0;
                for (size_t k = 0; name && is(nest, J_ARR) && k < nest->len; k++) of_nest |= str(nest->v[k]) && !strcmp(nest->v[k]->s, name);
                long long bits = type ? digits(type) : -1;
                if (of_nest) { reached++; direct &= is(laid, J_ARR) && !laid->len && bits >= 0; }
                else {
                    held++;
                    int one = is(laid, J_ARR) && laid->len == 1 && str(laid->v[0]) && (!strcmp(laid->v[0]->s, "1") || !strcmp(laid->v[0]->s, "2"));
                    direct &= one && bits >= 0;
                    if (one && bits >= 0) size += bits / 8 * (laid->v[0]->s[0] - '0');
                }
            }
            if (!direct || !held) size = 0;
            const J *bytes = at(seal, "cursor_bytes");
            told(is_closed && flag(at(seal, "nested"), J_TRUE) && none_foreign && size > 0 && size <= 4096 && is_whole(bytes) && bytes->i == size,
                 reached ? say("%s: nested cursor, %lld bytes, and %zu registers of the nest that it reaches", stem, size, reached) : say("%s: nested cursor, %lld bytes", stem, size));
        }
        if (says_closed || is_closed)
            told(is_closed && none_foreign && registers->len > 0 && at(seal, "laws")->len > 0, say("%s: closed, %zu registers, %zu laws, nothing in it that glean did not print", stem, registers->len, at(seal, "laws")->len));
    }
    for (int k = 0; k < names; k++) if (!hits[k]) told(0, say("no law matching filter %s in %s", argv[k + 2], shown));
    if (!matched || (!good && !bad)) told(0, say("no law checks executed in %s", shown));
    printf("%d passes and %d failures\n", good, bad);
    return bad > 0;
}
