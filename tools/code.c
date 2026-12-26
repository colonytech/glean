// code GLEAN: every program that has a journey, with its laws walked and with its laws done as the machine's own code.
//
// the machine inside glean walks a law step by step. where the processor is arm64 or x86-64 it also writes the law out as code for
// that processor and enters it. the two are two ways of doing one law, and they are held to each other where an instruction ends:
// the root an instruction leaves goes into what the journey has seen, so one line said both ways is every root the same.
//
// each program is gone on twice with nothing standing for its devices, walked and as code. the two have to say the same lines,
// word for word, and every journey has to return. the code is then said twice. it has to be the same bytes both times with every
// address read as nothing, so what is written follows from the program and the processor and from nothing else. those bytes are
// kept by their sha-256 in receipts/code.txt, a line for each program and processor, and the code written here has to be the
// code that is kept: one instruction written another way is another line. `make code KEEP=1` keeps what is written now.
//
// a law that stops has to stop both ways in the same words: a place past what is laid or borrowed, a number divided by nothing, an
// each past 2^63 - 1, a trade by nothing and a fn that asks itself deeper than 2^20. a fn that asks itself as deep as that, and
// two that ask each other, have to give their numbers both ways.
#include "tool.h"

static int bad, good;
static void told(int ok, const char *what) {
    bad += !ok; good += !!ok;
    size_t wide = points(what);
    printf("%s%*s%s\n", what, wide < 91 ? (int)(92 - wide) : 1, "", ok ? "pass" : "FAIL"); fflush(stdout);
}
// what a run said, without the one line that only a run of code says
static char *lines_of(const char *out) {
    List l = lines(out); Buf b = {0}; put(&b, "", 0);
    for (size_t i = 0; i < l.n; i++) if (!starts(l.v[i], "the laws: ")) { add(&b, l.v[i]); add(&b, "\n"); }
    return b.s;
}
static const char *last_line(const char *out) { List l = lines(strip(out)); return l.n ? l.v[l.n - 1] : ""; }
static char *keep_of(const char *line) { return keep(line, strcspn(line, " ")); }       // the processor a kept line is of
// the last line of the code said, as it is kept: the processor, the program, how many bytes, how many addresses and the sha-256
static char *kept_line(const char *seen, const char *stem) {
    unsigned long bytes = 0, addresses = 0; char proc[32] = "", sha[80] = "";
    if (sscanf(seen, "the code: %lu bytes for %31[^,], %lu addresses, sha256 %79s", &bytes, proc, &addresses, sha) != 4 || strlen(sha) != 64) return NULL;
    return say("%s %s %lu %lu %s", proc, stem, bytes, addresses, sha);
}

#define W "world w closed where\n  registers\n    a[k < 4] : i64\n    b[k < 1] : u64\n    c[k < 4] : i64\n    t[k]     : u64 lent\n  fns\n    down(n) = n < 1 ? 0 : 1 + down(n - 1)\n    even(n) = n < 1 ? 1 : odd(n - 1)\n    odd(n) = n < 1 ? 0 : even(n - 1)\n    twice(n) = down(n) + down(n)\n"
// a law that stops, and the words it stops in
static const struct { const char *name, *text, *words; } STOPS[] = {
    {"a place past what is laid", W "law puts(i) of w { a[i] += 1 }\njourney j { puts(4) }\n", "puts: a[4] is past the 4 that are laid"},
    {"a place read past what is laid", W "law reads(i) of w { a[0] += c[i] }\njourney j { reads(9) }\n", "reads: c[9] is past the 4 that are laid"},
    {"a place past what was borrowed", W "law lends(i) of w { borrow t[2] { t[i] += 1  t[i] -= 1 } }\njourney j { lends(2) }\n", "lends: t[2] is past the 2 that are borrowed"},
    {"a number divided by nothing", W "law over(n) of w { a[0] += 7 / n }\njourney j { over(0) }\n", "over: a number is divided by nothing"},
    {"what is left of a number divided by nothing", W "law rest(n) of w { a[0] += 7 % n }\njourney j { rest(0) }\n", "rest: a number is divided by nothing"},
    {"a law that stops after it has changed places", W "law mid(n) of w { each k < 4 { a[k] += 10 / (n - k) } }\njourney j { mid(2) }\n", "mid: a number is divided by nothing"},
    {"an each past 2^63 - 1", W "law sets(n) of w { b[0] += n }\nlaw counts() of w { each k < b[0] { a[0] += 1 } }\njourney j { sets(-1) counts() }\n", "counts: each counts as far as 2^63 - 1 and no further"},
    {"a trade by nothing", W "law trades(m) of w { trade a[0] by m, c[1] by 3 }\njourney j { trades(0) }\n", "trades: a and c trade by nothing"},
    {"a fn that asks itself deeper than 2^20", W "law lays(n) of w { a[0] += down(n) }\njourney j { lays(1048576) }\n", "lays: a fn asks itself 1048576 deep and no deeper"},
    {"two fns that ask each other deeper than 2^20", W "law pairs(n) of w { a[0] += even(n) + 2 * odd(n) }\njourney j { pairs(1048576) }\n", "pairs: a fn asks itself 1048576 deep and no deeper"},
};
// a law that asks a fn as deep as it goes, and the line it has to say both ways
static const struct { const char *name, *text; } DEEPS[] = {
    {"a fn that asks itself 2^20 deep", W "law lays(n) of w { a[0] += down(n) }\njourney j { round { lays(1048575) back lays(1048575) } }\n"},
    {"two fns that ask each other 2^20 deep", W "law pairs(n) of w { a[0] += even(n) + 2 * odd(n) }\njourney j { round { pairs(1048575) back pairs(1048575) } }\n"},
    {"a fn that asks itself twice over, and a fn that asks it", W "law both(n) of w { a[0] += twice(n) + down(n / 2) * down(3) }\njourney j { round { both(1000) back both(1000) } }\n"},
};

int main(int argc, char **argv) {
    if (argc < 2) die("code GLEAN [FOLDER]");
    char *glean = real(argv[1]), *folder = real(argc > 2 ? argv[2] : "examples"), *tmp;
    mkdirs(".build"); tmp = tempdir(".build");
    Re *goes = own("^journey\\s+\\w+", 1);
    const char *kept_at = "receipts/code.txt"; const int keeps = getenv("GLEAN_CODE_KEEP") != NULL;
    char *kept_text = slurp(kept_at, NULL); List kept = lines(kept_text ? kept_text : ""), now = {0};
    int programs = 0, home = 0;
    List all = listdir(folder);
    for (size_t f = 0; f < all.n; f++) {
        char *path = at_path(folder, all.v[f]);
        if (all.v[f][0] == '.' || !is_program(path) || starts(all.v[f], "refused")) continue;
        char *source = program_text(path), *stem = ends(all.v[f], ".glean") ? keep(all.v[f], strlen(all.v[f]) - 6) : copy_of(all.v[f]);
        if (!source || !matches(goes, source)) continue;
        programs++;
        double t0 = now_ms(); Ran w = run(ARGV(glean, "--run", path, "--walked"), (How){0});
        double t1 = now_ms(); Ran c = run(ARGV(glean, "--run", path, "--coded"), (How){0});
        double t2 = now_ms();
        if (c.code && strstr(c.err, "can not be done as the machine's own code")) { told(0, say("%s: %s", stem, strip(c.err))); continue; }
        List said = lines(strip(w.out)); int back = !w.code && !c.code && said.n >= 2 && starts(said.v[said.n - 1], "the machine: ");
        for (size_t i = 0; i + 1 < said.n; i++) back &= ends(said.v[i], ", returned") || starts(said.v[i], "the ports: ");
        const int same = !strcmp(lines_of(w.out), lines_of(c.out)) && !strcmp(w.err, c.err) && strstr(c.out, "\nthe laws: ") && !strstr(w.out, "\nthe laws: ");
        told(back && same, say("%s: %s, walked in %.2f s and as the machine's own code in %.2f s", stem, said.n ? said.v[0] : "nothing was said", (t1 - t0) / 1e3, (t2 - t1) / 1e3));
        if (!(back && same)) { printf("walked:\n%s%s\nas code:\n%s%s\n", w.out, w.err, c.out, c.err); continue; }
        Ran k1 = run(ARGV(glean, "--code", path), (How){0}), k2 = run(ARGV(glean, "--code", path), (How){0});
        const char *seen = last_line(k1.out);
        const int twice = !k1.code && !k2.code && starts(seen, "the code: ") && strstr(seen, " with every address read as nothing") && !strcmp(k1.out, k2.out);
        told(twice, twice ? say("%s: %.*s, written twice", stem, (int)(strstr(seen, ", sha256 ") - seen), seen) : say("%s: its code is not the same bytes twice", stem));
        if (!twice) { printf("%s%s\n%s%s\n", k1.out, k1.err, k2.out, k2.err); continue; }
        char *line = kept_line(seen, stem);
        if (line) push(&now, line);
        if (!keeps) {
            const int is = line && has(&kept, line);
            told(is, is ? say("%s: the code is the code that is kept in %s", stem, kept_at) : say("%s: the code is not the code that is kept in %s", stem, kept_at));
            if (!is) { printf("written: %s\n", line ? line : seen); continue; }
        }
        home++;
    }
    if (!programs) told(0, "no program with a journey was found");
    if (keeps && now.n) {                   // what is written now is kept, beside what is kept for every other processor
        char *proc = keep_of(now.v[0]); List all_kept = {0};
        for (size_t i = 0; i < kept.n; i++) if (*kept.v[i] && strcmp(keep_of(kept.v[i]), proc)) push(&all_kept, kept.v[i]);
        for (size_t i = 0; i < now.n; i++) push(&all_kept, now.v[i]);
        sort(&all_kept);
        spit_text(kept_at, say("%s\n", join(&all_kept, "\n")));
        printf("kept: %zu lines of %s in %s\n", now.n, proc, kept_at);
    }
    int held = 0;
    for (size_t i = 0; i < sizeof STOPS / sizeof *STOPS; i++) {
        char *path = at_path(tmp, say("stop%zu.glean", i)); spit_text(path, STOPS[i].text);
        Ran w = run(ARGV(glean, "--run", path, "--walked"), (How){0}), c = run(ARGV(glean, "--run", path, "--coded"), (How){0});
        const int ok = w.code && c.code && strstr(w.err, STOPS[i].words) && !strcmp(w.err, c.err) && !strcmp(lines_of(w.out), lines_of(c.out));
        told(ok, say("%s: stopped both ways in the same words", STOPS[i].name));
        if (!ok) printf("walked:\n%s%s\nas code:\n%s%s\n", w.out, w.err, c.out, c.err);
        held += ok;
    }
    for (size_t i = 0; i < sizeof DEEPS / sizeof *DEEPS; i++) {
        char *path = at_path(tmp, say("deep%zu.glean", i)); spit_text(path, DEEPS[i].text);
        Ran w = run(ARGV(glean, "--run", path, "--walked"), (How){0}), c = run(ARGV(glean, "--run", path, "--coded"), (How){0});
        const int ok = !w.code && !c.code && strstr(w.out, "j: 2 instructions") && strstr(w.out, ", returned") && !strcmp(lines_of(w.out), lines_of(c.out)) && !strcmp(w.err, c.err);
        told(ok, say("%s: the same line both ways", DEEPS[i].name));
        if (!ok) printf("walked:\n%s%s\nas code:\n%s%s\n", w.out, w.err, c.out, c.err);
        held += ok;
    }
    rmtree(tmp);
    if (programs && programs == home && held == (int)(sizeof STOPS / sizeof *STOPS + sizeof DEEPS / sizeof *DEEPS) && !bad)
        printf("code: %d %s out and back as the machine's own code, the roots seen are the roots walked\n", programs, programs == 1 ? "program" : "programs");
    printf("%d passes and %d failures\n", good, bad);
    return bad > 0;
}
