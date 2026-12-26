// ports GLEAN: every program that stands on the ports of the machine, shown, touched and heard.
//
// a register stands on a port, and where a journey names the port the register crosses. light goes out as liquidlight holds it,
// one word for each pixel. sound goes out a band at a time. touch comes in as softpoint's glass, sixteen points of four words.
//
// each program is gone on twice with the same files standing for its devices: by the machine inside glean, and by the c glean
// prints of the whole program, on three builds. the two have to say one line and leave one film of light and one tape of sound,
// byte for byte. read from its end a journey gives the same light and sound again, so a film and a tape read the same from
// either end. the glass is made here: sixteen points that come down one after another, cross the stage and leave it.
//
// for the stage the film and the tape are also worked out here, from the glass alone and by what its two laws say they do. what
// the machine left has to be that.
#include "tool.h"
#include <inttypes.h>

static int bad, good;
static void told(int ok, const char *what) {
    bad += !ok; good += !!ok;
    size_t wide = points(what);
    printf("%s%*s%s\n", what, wide < 91 ? (int)(92 - wide) : 1, "", ok ? "pass" : "FAIL"); fflush(stdout);
}

// ---------------------------------------------------------------- the glass

enum { POINTS = 16, PLANE = 256, DATES = 64 };
typedef struct { int32_t x, y; uint32_t held, word; } Point;         // softpoint's point: across and down in 1/256 of a pixel, the name the device gave it, its word
_Static_assert(sizeof(Point) == 16 && sizeof(Point) * POINTS == PLANE, "sixteen points of four words");

// the glass at date d. point f comes down at date f where its line begins, moves along it for twenty-four dates and leaves where
// it last was. its word is odd while it is down. the last three lines run off the stage, to the left, to the right and below
static void glass(unsigned d, Point p[POINTS]) {
    for (unsigned f = 0; f < POINTS; f++) {
        p[f] = (Point){0};
        if (d < f) continue;
        const int down = d < f + 24; const int32_t t = down ? (int32_t)(d - f) : 23;
        int32_t x = (5 + 7 * (int32_t)f + 3 * t) * 256 + 16 * (int32_t)f + 5 * t, y = (2 + 4 * (int32_t)f + t) * 256 + 9 * t;
        if (f == 13) x = (20 - 3 * t) * 256;
        if (f == 14) x = (110 + 2 * t) * 256 + 128;
        if (f == 15) y = (60 + t) * 256;
        p[f] = (Point){x, y, 100 + f, (down ? 1u : 2u) | 40u << 4 | (uint32_t)f << 16};
    }
}
static void planes_to(const char *path) {
    Buf b = {0};
    for (unsigned d = 0; d < DATES; d++) { Point p[POINTS]; glass(d, p); put(&b, p, sizeof p); }
    spit(path, b.s, b.n);
}

// ---------------------------------------------------------------- the stage, worked out from its two laws

enum { ROWS = 72, COLUMNS = 128, PLACES = 800, CHANNELS = 2 };
// leave: a point that is down and on the stage flips its ink on the pixel it stands on. sing: a point that is down and no lower than
// the stage adds a square wave to the channel of its number, 1200 up and 1200 down, whose half turn is 24 places and one more for
// each pixel down. the film holds the light after each date, and the tape the band of each date
static int stage_is(const unsigned char *film, size_t film_n, const unsigned char *tape, size_t tape_n, unsigned dates) {
    static uint32_t light[ROWS][COLUMNS]; static int16_t air[PLACES][CHANNELS];
    if (film_n != (size_t)dates * 2 * sizeof light || tape_n != (size_t)dates * 2 * sizeof air) return 0;
    memset(light, 0, sizeof light);
    for (unsigned d = 0; d < dates; d++) {
        Point p[POINTS]; glass(d, p);
        memset(air, 0, sizeof air);
        for (unsigned f = 0; f < POINTS; f++) {
            if (!(p[f].word & 1)) continue;
            if (p[f].x >= 0 && p[f].y >= 0 && (p[f].x >> 8) < COLUMNS && (p[f].y >> 8) < ROWS) light[p[f].y >> 8][p[f].x >> 8] ^= UINT32_C(1023) << (10 * (f % 3));
            if (p[f].y >= 0 && (p[f].y >> 8) < ROWS) {
                const int64_t half = 24 + (p[f].y >> 8);
                for (int64_t k = 0; k < PLACES; k++) air[k][f % 2] = (int16_t)(air[k][f % 2] + ((((int64_t)d * PLACES + k) / half) & 1 ? 1200 : -1200));
            }
        }
        if (memcmp(film + (size_t)d * sizeof light, light, sizeof light) || memcmp(tape + (size_t)d * sizeof air, air, sizeof air)) return 0;
    }
    return 1;
}

// ---------------------------------------------------------------- a program through its ports

static int reads_same(const unsigned char *all, size_t n, size_t plane) {       // from either end, a plane at a time
    if (!plane || n % plane) return 0;
    const size_t planes = n / plane;
    for (size_t i = 0; i < planes / 2; i++) if (memcmp(all + i * plane, all + (planes - 1 - i) * plane, plane)) return 0;
    return planes % 2 == 0;
}
static uint64_t after(const char *text, const char *word) { const char *at = strstr(text, word); return at ? strtoull(at + strlen(word), NULL, 10) : 0; }

int main(int argc, char **argv) {
    char *root = real("."), *out = at_path(root, ".build/ports");
    const char *glean = argc > 1 ? argv[1] : getenv("GLEAN") ? getenv("GLEAN") : at_path(root, ".build/toolchain/bin/glean"), *cc = getenv("CC") ? getenv("CC") : "cc";
    char *bin = real(glean); if (strrchr(bin, '/')) *strrchr(bin, '/') = 0;
    char *beside = say("%s/../lib/glean", bin);
    rmtree(out); mkdirs(out);
    Re *on[3] = {own(":\\s*\\w+\\s+on\\s+light\\b", 1), own(":\\s*\\w+\\s+on\\s+sound\\b", 1), own(":\\s*\\w+\\s+on\\s+touch\\b", 1)};
    char *glass_file = at_path(out, "glass.planes"); planes_to(glass_file);
    List files = {0}, here = listdir("examples"), more = found(root, "stack/*/laws/*.glean");
    for (size_t i = 0; i < here.n; i++) if (here.v[i][0] != '.' && is_program(at_path("examples", here.v[i]))) push(&files, at_path("examples", here.v[i]));     // a file, or a folder of files
    for (size_t i = 0; i < more.n; i++) push(&files, more.v[i]);
    sort(&files);
    int programs = 0, home = 0, shown = 0, heard = 0, touched = 0;
    for (size_t f = 0; f < files.n; f++) {
        const char *name = strrchr(files.v[f], '/') ? strrchr(files.v[f], '/') + 1 : files.v[f];
        if (starts(name, "refused")) continue;
        char *source = program_text(files.v[f]), *stem = ends(name, ".glean") ? keep(name, strlen(name) - 6) : copy_of(name);
        int has[3] = {0}, any = 0;
        for (int k = 0; source && k < 3; k++) any |= has[k] = matches(on[k], source);
        if (!any) continue;
        programs++;
        // what stands for each device: a film, a tape and the glass, for the machine and for each build of the c
        char *film = say("%s/%s.film", out, stem), *tape = say("%s/%s.tape", out, stem);
        List args = {0}; push(&args, (char *)glean); push(&args, "--run"); push(&args, files.v[f]);
        if (has[0]) { push(&args, "--light"); push(&args, film); }
        if (has[1]) { push(&args, "--sound"); push(&args, tape); }
        if (has[2]) { push(&args, "--touch"); push(&args, glass_file); }
        push(&args, NULL);
        Ran m = run(args.v, (How){0});
        List said = lines(strip(m.out)); int back = !m.code && said.n >= 3 && starts(said.v[said.n - 2], "the ports: ") && starts(said.v[said.n - 1], "the machine: ");
        for (size_t i = 0; i + 2 < said.n; i++) back &= ends(said.v[i], ", returned");
        told(back, say("%s: %zu %s out and back through the ports of the machine", stem, said.n > 2 ? said.n - 2 : 0, said.n == 3 ? "journey" : "journeys"));
        if (!back) { printf("%s%s\n", m.out, m.err); continue; }
        const char *crossed = said.v[said.n - 2];
        const uint64_t lights = after(crossed, "light crossed "), light_bytes = after(crossed, "times and gave "), sounds = after(crossed, "sound crossed "),
                       sound_bytes = after(strstr(crossed, "sound crossed "), "times and gave "), touches = after(crossed, "touch crossed "), gave = after(strstr(crossed, "touch crossed "), "times and gave ");
        Buf went = {0}; for (size_t i = 0; i + 2 < said.n; i++) { if (i) add(&went, "\n"); add(&went, said.v[i]); }
        // the same program, said whole in c, on three builds
        Ran w = run(ARGV((char *)glean, "--whole", files.v[f]), (How){0});
        if (w.code || !*strip(w.out)) { told(0, say("%s: it was not said whole in c", stem)); printf("%s%s\n", w.out, w.err); continue; }
        char *whole = say("%s/%s.c", out, stem); spit(whole, w.out, w.out_n);
        const char *build[3] = {"o3", "o0", "true"}; int same = 1;
        size_t film_n = 0, tape_n = 0; unsigned char *film_is = has[0] ? (unsigned char *)slurp(film, &film_n) : NULL, *tape_is = has[1] ? (unsigned char *)slurp(tape, &tape_n) : NULL;
        for (int k = 0; k < 3 && same; k++) {
            char *exe = say("%s/%s-%s", out, stem, build[k]), *film2 = say("%s.film", exe), *tape2 = say("%s.tape", exe);
            Ran made = k == 2 ? run(ARGV((char *)cc, "-O2", "-DGLEAN_TRUE", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", beside, whole, "-o", exe, "-lm"), (How){0})
                              : run(ARGV((char *)cc, k ? "-O0" : "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", beside, whole, "-o", exe, "-lm"), (How){0});
            if (made.code) { told(0, say("%s: %s failed to compile", stem, build[k])); printf("%s%s\n", made.out, made.err); same = 0; break; }
            List a = {0}; push(&a, exe);
            if (has[0]) { push(&a, "--light"); push(&a, film2); }
            if (has[1]) { push(&a, "--sound"); push(&a, tape2); }
            if (has[2]) { push(&a, "--touch"); push(&a, glass_file); }
            push(&a, NULL);
            Ran r = run(a.v, (How){0});
            if (r.code || strcmp(strip(r.out), went.s)) { told(0, say("%s: %s does not say what the machine says", stem, build[k])); printf("the machine:\n%s\n%s:\n%s%s\n", went.s, build[k], r.out, r.err); same = 0; break; }
            size_t n2 = 0; unsigned char *other;
            if (has[0]) { other = (unsigned char *)slurp(film2, &n2); if (!other || n2 != film_n || memcmp(other, film_is, n2)) { told(0, say("%s: %s leaves another film of light", stem, build[k])); same = 0; break; } free(other); }
            if (has[1]) { other = (unsigned char *)slurp(tape2, &n2); if (!other || n2 != tape_n || memcmp(other, tape_is, n2)) { told(0, say("%s: %s leaves another tape of sound", stem, build[k])); same = 0; break; } free(other); }
        }
        if (!same) continue;
        told(1, say("%s: %s%s, %sthe machine and the printed c on three builds", stem, said.v[0], said.n > 3 ? say(" and %zu more", said.n - 3) : "",
                    has[0] && has[1] ? "one film and one tape, " : has[0] ? "one film, " : has[1] ? "one tape, " : ""));
        int whole_film = !has[0] || (lights && film_n == light_bytes && reads_same(film_is, film_n, (size_t)(light_bytes / lights)));
        int whole_tape = !has[1] || (sounds && tape_n == sound_bytes && reads_same(tape_is, tape_n, (size_t)(sound_bytes / sounds)));
        if (has[0] && has[1]) told(whole_film && whole_tape, say("%s: light crossed %" PRIu64 " times and sound %" PRIu64 ", and what they left reads the same from either end", stem, lights, sounds));
        else if (has[0]) told(whole_film, say("%s: light crossed %" PRIu64 " times, and the film it left reads the same from either end", stem, lights));
        else if (has[1]) told(whole_tape, say("%s: sound crossed %" PRIu64 " times, and the tape it left reads the same from either end", stem, sounds));
        if (has[2]) told(touches && gave, say("%s: touch crossed %" PRIu64 " times and gave %" PRIu64 " instructions, out and back", stem, touches, gave));
        if (!strcmp(stem, "stage")) told(lights % 2 == 0 && stage_is(film_is, film_n, tape_is, tape_n, (unsigned)(lights / 2)), "stage: the film and the tape are what its two laws make of the glass, worked out here");
        if (whole_film && whole_tape && (!has[2] || (touches && gave))) { home++; shown += has[0]; heard += has[1]; touched += has[2]; }
    }
    if (!programs) told(0, "no program stands on a port");
    if (programs && programs == home && !bad)
        printf("ports: %d %s through the ports of the machine, %d shown, %d touched and %d heard, each returned\n", programs, programs == 1 ? "program" : "programs", shown, touched, heard);
    printf("%d passes and %d failures\n", good, bad);
    return bad > 0;
}
