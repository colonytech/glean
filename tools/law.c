// law FOLDER [NAME...]: every program in the folder, through the phases in their order.
//
//     model      the laws themselves, written once and forward
//     proof      each loses nothing, checked by the kernel, and `returns` stands for it
//     retire     no host is written in c and no way back is written by hand: a journey is written in glean
//     machine    its journeys gone on by the machine inside glean, out and back on the page and the bank
//     native1-3  the same journeys by the c that glean prints of the whole program, at -O3, at -O0 and with every number
//                the theorem asks for looked at
//     positive   the machine and the three stand on one line: as many instructions, the same roots seen, and all of them returned
//     witness    not one of the numbers was wrong, and the machine was asked for as many as the c
//
// a file whose name begins with refused holds laws that would lose something, laws that step out of a closed world, worlds
// that are not what they say and journeys that can not be gone on. each has to be refused where it stands, in the words above
// it. a closed world also gives its seal, and the seal has to say that nothing in it was written anywhere else. names after
// the folder choose the files.
#include "tool.h"

static int bad, good;
static const char *SEAL_KEYS[] = {"glean", "world", "closed", "bytes", "registers", "lent", "fns", "laws", "foreign", NULL};

static void told(int ok, const char *what) {
    bad += !ok; good += !!ok;
    size_t wide = points(what);
    printf("%s%*s%s\n", what, wide < 91 ? (int)(92 - wide) : 1, "", ok ? "pass" : "FAIL"); fflush(stdout);
}
static int blank(const char *s) { while (*s) if (!isspace((unsigned char)*s++)) return 0; return 1; }
static int flag(const J *j, int k) { return j && j->k == k; }
static long long digits(const char *s) { s += strcspn(s, "0123456789"); return *s ? strtoll(s, NULL, 10) : -1; }
// how many numbers a run says it was asked for, where it says none of them was wrong. -1 where it does not say so
static long long asked_of(const char *text) {
    const char *at = strstr(text, " numbers were asked for and 0 of them were wrong");
    if (!at) return -1;
    const char *from = at; while (from > text && isdigit((unsigned char)from[-1])) from--;
    return from < at ? strtoll(from, NULL, 10) : -1;
}

// one seal, whole, or nothing and the reason
static const J *seal_read(const char *text, char **why) {
    const char *reason; const J *j = json(text, &reason);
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
// the seals of a program, one for each of its worlds that has a law, or nothing and the reason
typedef struct { const J **v; size_t n; } Seals;
static Seals seals_of(const char *glean, const char *law, char **why) {
    Seals s = {0};
    Ran p = run(ARGV((char *)glean, "--seal", (char *)law), (How){0});
    if (p.code || blank(p.out)) { char *all = strip(say("%s%s", p.out, p.err)); *why = *all ? all : say("exit %d with empty seal", p.code); return s; }
    s.v = need(sizeof *s.v * (count(p.out, "\n{") + 2));
    for (char *at_ = p.out; at_; ) {                                        // a seal begins a line with its brace
        char *next = strstr(at_, "\n{");
        const J *j = seal_read(next ? keep(at_, (size_t)(next - at_)) : at_, why);
        if (!j) { s.n = 0; return s; }
        s.v[s.n++] = j;
        at_ = next ? next + 1 : NULL;
    }
    if (!s.n) *why = "no seal in what was said";
    return s;
}

int main(int argc, char **argv) {
    if (argc < 2) die("law FOLDER [NAME...]");
    char *root = real("."), *folder = real(argv[1]), *out = at_path(root, ".build/law");
    const char *glean = getenv("GLEAN") ? getenv("GLEAN") : at_path(root, ".build/toolchain/bin/glean"), *cc = getenv("CC") ? getenv("CC") : "cc";
    const char *shown = strrchr(folder, '/') ? strrchr(folder, '/') + 1 : folder;
    mkdirs(out);
    Re *closed = own("^world\\s+\\w+\\s+closed\\s+where\\b", 1), *goes = own("^journey\\s+\\w+", 1);
    // what the printed c of a whole program needs beside it stands in the toolchain, with glean
    char *bin = real(glean); if (strrchr(bin, '/')) *strrchr(bin, '/') = 0;
    char *beside = say("%s/../lib/glean", bin);
    int programs = 0, home = 0;
    List all = listdir(folder), laws = {0};
    for (size_t i = 0; i < all.n; i++) if (all.v[i][0] != '.' && is_program(at_path(folder, all.v[i]))) push(&laws, all.v[i]);        // a file, or a folder of files
    if (!laws.n) told(0, say("no glean file found in %s", shown));
    int names = argc - 2, matched = 0, *hits = need(sizeof *hits * (size_t)(names + 1));
    for (size_t f = 0; f < laws.n; f++) {
        char *stem = ends(laws.v[f], ".glean") ? keep(laws.v[f], strlen(laws.v[f]) - 6) : copy_of(laws.v[f]), *law = at_path(folder, laws.v[f]);
        if (names) { int any = 0; for (int k = 0; k < names; k++) if (starts(stem, argv[k + 2])) { hits[k]++; any = 1; } if (!any) continue; }
        matched++;
        if (starts(laws.v[f], "refused")) {
            char *source = slurp(law, NULL); List text = lines(source ? source : ""); size_t dues = 0;
            Ran p = run(ARGV((char *)glean, "--json", law), (How){0});
            for (size_t n = 2; n <= text.n; n++) if ((starts(text.v[n - 1], "law ") || starts(text.v[n - 1], "world ") || starts(text.v[n - 1], "journey ") || starts(text.v[n - 1], "part ")) && starts(text.v[n - 2], "-- ")) dues++;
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
            for (size_t n = 2; n <= text.n; n++) if ((starts(text.v[n - 1], "law ") || starts(text.v[n - 1], "world ") || starts(text.v[n - 1], "journey ") || starts(text.v[n - 1], "part ")) && starts(text.v[n - 2], "-- ")) {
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
        char *source = program_text(law), *host = say("%s/%s.c", folder, stem);
        int says_closed = matches(closed, source);
        told(!is_file(host), say("%s: no host in c, and no way back written by hand", stem));
        if (matches(goes, source)) {
            programs++;
            t = now_ms();
            Ran m = run(ARGV((char *)glean, "--run", law), (How){0});
            t = (now_ms() - t) / 1000;
            List said = lines(strip(m.out)); int back = !m.code && said.n >= 2 && starts(said.v[said.n - 1], "the machine: ");
            for (size_t i = 0; i + 1 < said.n; i++) back &= ends(said.v[i], ", returned");
            told(back, say("%s: %zu %s out and back on the page and the bank in %.2f s", stem, said.n ? said.n - 1 : 0, said.n == 2 ? "journey" : "journeys", t));
            if (!back) { printf("%s%s\n", m.out, m.err); continue; }
            Buf went = {0}; for (size_t i = 0; i + 1 < said.n; i++) { if (i) add(&went, "\n"); add(&went, said.v[i]); }
            Ran w = run(ARGV((char *)glean, "--whole", law), (How){0});
            if (w.code || blank(w.out)) { told(0, say("%s: it was not said whole in c", stem)); printf("%s%s\n", w.out, w.err); continue; }
            char *whole = say("%s/%s.c", out, stem); spit(whole, w.out, w.out_n);
            const char *build[3] = {"o3", "o0", "true"}; int same = 1; long long asked = -1;
            for (int k = 0; k < 3 && same; k++) {
                char *exe = say("%s/%s-%s", out, stem, build[k]);
                Ran made = k == 2 ? run(ARGV((char *)cc, "-O2", "-DGLEAN_TRUE", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", beside, whole, "-o", exe, "-lm"), (How){0})
                                  : run(ARGV((char *)cc, k ? "-O0" : "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", beside, whole, "-o", exe, "-lm"), (How){0});
                if (made.code) { told(0, say("%s: %s failed to compile", stem, build[k])); printf("%s%s\n", made.out, made.err); same = 0; break; }
                Ran r = run(ARGV(exe), (How){0});
                if (r.code || strcmp(strip(r.out), went.s)) { told(0, say("%s: %s does not say what the machine says", stem, build[k])); printf("the machine:\n%s\n%s:\n%s%s\n", went.s, build[k], r.out, r.err); same = 0; }
                if (k == 2) asked = asked_of(r.err);
            }
            if (!same) continue;
            told(1, say("%s: %s%s, the machine and the printed c on three builds", stem, said.v[0], said.n > 2 ? say(" and %zu more", said.n - 2) : ""));
            told(asked >= 0 && asked == asked_of(said.v[said.n - 1]), say("%s: %lld numbers were asked for and 0 of them were wrong, by the machine and by the printed c", stem, asked));
            home++;
        }
        char *why; Seals sealed = seals_of(glean, law, &why);
        if (!sealed.n) { told(0, say("%s: seal failed (%s)", stem, head(why, 80))); continue; }
        size_t all_registers = 0, all_laws = 0; int all_closed = 1, all_home = 1;
        for (size_t k = 0; k < sealed.n; k++) {
            all_registers += at(sealed.v[k], "registers")->len; all_laws += at(sealed.v[k], "laws")->len;
            all_closed &= flag(at(sealed.v[k], "closed"), J_TRUE); all_home &= !at(sealed.v[k], "foreign")->len;
        }
        for (size_t k = 0; k < sealed.n; k++) {
        const J *seal = sealed.v[k];
        const J *registers = at(seal, "registers"); int is_closed = flag(at(seal, "closed"), J_TRUE), none_foreign = !at(seal, "foreign")->len;
        if (flag(at(seal, "nested"), J_TRUE)) {
            const J *nest = at(seal, "nest"); long long size = 0; size_t held = 0, reached = 0; int direct = 1;
            for (size_t i = 0; i < registers->len; i++) {
                const J *r = registers->v[i], *laid = at(r, "laid"); const char *name = str(at(r, "name")), *type = str(at(r, "type")); int of_nest = 0;
                for (size_t k = 0; name && is(nest, J_ARR) && k < nest->len; k++) of_nest |= str(nest->v[k]) && !strcmp(nest->v[k]->s, name);
                long long bits = type ? digits(type) : -1;
                if (of_nest) { reached++; direct &= is(laid, J_ARR) && !laid->len && bits >= 0; }
                else {
                    held++;
                    int one = is(laid, J_ARR) && laid->len == 1 && is_whole(laid->v[0]) && (laid->v[0]->i == 1 || laid->v[0]->i == 2);
                    direct &= one && bits >= 0;
                    if (one && bits >= 0) size += bits / 8 * laid->v[0]->i;
                }
            }
            if (!direct || !held) size = 0;
            const J *bytes = at(seal, "cursor_bytes");
            told(is_closed && flag(at(seal, "nested"), J_TRUE) && none_foreign && size > 0 && size <= 4096 && is_whole(bytes) && bytes->i == size,
                 reached ? say("%s: nested cursor, %lld bytes, and %zu registers of the nest that it reaches", stem, size, reached) : say("%s: nested cursor, %lld bytes", stem, size));
        }
        }
        if (says_closed || all_closed)
            told(all_closed && all_home && all_registers > 0 && all_laws > 0, say("%s: closed, %zu registers, %zu laws, nothing in it that glean did not print", stem, all_registers, all_laws));
    }
    for (int k = 0; k < names; k++) if (!hits[k]) told(0, say("no law matching filter %s in %s", argv[k + 2], shown));
    if (!matched || (!good && !bad)) told(0, say("no law checks executed in %s", shown));
    if (programs && programs == home && !bad) printf("machine: %d %s out and back on one page of 4096 bytes and one bank, each returned\n", programs, programs == 1 ? "program" : "programs");
    printf("%d passes and %d failures\n", good, bad);
    return bad > 0;
}
