// quantum GLEAN [NUMBER ...]: gates that glean has not seen, brought to examples/quantum.glean by a holder that works them out
// another way.
//
// the program in examples/quantum.glean keeps a state as the addresses that have an amplitude, each address a set of sites, and
// it does a gate as a table of amplitudes on the sites that stand under it. this tool is the other side. for every number it is
// given it draws a width of site, some sites of that width, a first state and a few gates. each gate is a run of small steps on
// one, two or three sites, drawn here and written nowhere else: a split, a turn of an eighth, of a quarter or of a half, a
// crossing, a crossing that one or two other sites decide, and a turn by a fraction such as 3/5 and 4/5, about the site or where
// the site stands at one. the tool multiplies the steps into one table of whole numbers and hands glean the
// table, entry by entry. it keeps its own state as a plain row of amplitudes, one for every address of the sites in play, and does
// the small steps on that row one after another. it never does the table.
//
// after every gate the journey it writes says what each address has to hold, and glean goes on the journey with its laws walked
// and with its laws done as the machine's own code. both have to say the same line and both have to return. so the gate glean was
// handed is the gate the steps make, amplitude for amplitude, on sites whose numbers run to 256 bits. one journey with one number
// put wrong has to be lost, walked and as code, in the same words.
#include "tool.h"

static int bad, good;
static void told(int ok, const char *what) {
    bad += !ok; good += !!ok;
    size_t wide = points(what);
    printf("%s%*s%s\n", what, wide < 91 ? (int)(92 - wide) : 1, "", ok ? "pass" : "FAIL"); fflush(stdout);
}

// ---------------------------------------------------------------- what is drawn

static uint64_t drawn;
static uint64_t draw(void) {
    uint64_t z = (drawn += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}
static int below(int n) { return (int)(draw() % (uint64_t)n); }

// ---------------------------------------------------------------- amplitudes: a + b w + c w^2 + d w^3, w the eighth root of one

typedef struct { int64_t v[4]; } Amp;
static Amp sum_of(Amp x, Amp y) { for (int i = 0; i < 4; i++) x.v[i] += y.v[i]; return x; }
static Amp less(Amp x, Amp y) { for (int i = 0; i < 4; i++) x.v[i] -= y.v[i]; return x; }
static Amp turned(Amp x, int eighths) { for (; eighths > 0; eighths--) x = (Amp){{-x.v[3], x.v[0], x.v[1], x.v[2]}}; return x; }
static Amp times(Amp x, int64_t n) { for (int i = 0; i < 4; i++) x.v[i] *= n; return x; }

// three sides of a right triangle in whole numbers: p/h and q/h are a turn
static const int64_t SIDES[3][3] = {{3, 4, 5}, {5, 12, 13}, {8, 15, 17}};

// a small step on the sites a, b and c of a gate, with the triangle of a turn by a fraction
typedef struct { char kind; int a, b, c, sides; } Step;
enum { SITES = 5, WORDS = 4, STEPS = 12, GATES = 4 };

// the step done on a row of amplitudes, where site i of the gate is bit at[i] of an address
static void step(Amp *row, int bits, Step s, const int *at) {
    const size_t n = (size_t)1 << bits, a = (size_t)1 << at[s.a], b = (size_t)1 << at[s.b], c = (size_t)1 << at[s.c];
    for (size_t x = 0; x < n; x++) {
        Amp p = row[x];
        switch (s.kind) {
        case 'h': if (!(x & a)) { Amp r = row[x | a]; row[x] = sum_of(p, r); row[x | a] = less(p, r); } break;
        case 't': if (x & a) row[x] = turned(p, 1); break;
        case 's': if (x & a) row[x] = turned(p, 2); break;
        case 'z': if (x & a) row[x] = turned(p, 4); break;
        case 'x': if (!(x & a)) { row[x] = row[x | a]; row[x | a] = p; } break;
        case 'c': if ((x & a) && !(x & b)) { row[x] = row[x | b]; row[x | b] = p; } break;
        case 'o': if ((x & a) && (x & b) && !(x & c)) { row[x] = row[x | c]; row[x | c] = p; } break;
        case 'r': if (!(x & a)) {                                     // the rows p, -q and q, p, which make h * h with their adjoint
            Amp r = row[x | a]; const int64_t *t = SIDES[s.sides];
            row[x] = less(times(p, t[0]), times(r, t[1])); row[x | a] = sum_of(times(p, t[1]), times(r, t[0]));
        } break;
        case 'g': {                                                   // h where the site stands at nought, p + q i where it stands at one
            const int64_t *t = SIDES[s.sides];
            row[x] = x & a ? sum_of(times(p, t[0]), times(turned(p, 2), t[1])) : times(p, t[2]);
        } break;
        }
    }
}

typedef struct { int sites, steps; int64_t norm; Step step[STEPS]; int order[SITES]; Amp table[8][8]; } Gate;

static Gate gate_drawn(int in_play) {
    Gate g = {0};
    g.sites = 1 + below(in_play < 3 ? in_play : 3);
    g.steps = 3 + below(STEPS - 2);
    g.norm = 1;
    for (int i = 0; i < g.steps; i++) {
        const char *kinds = g.sites == 1 ? "hhtszxrg" : g.sites == 2 ? "hhtszxccrg" : "hhtszxccorg";
        Step s = {kinds[below((int)strlen(kinds))], below(g.sites), 0, 0, below(3)};
        const int64_t makes = s.kind == 'h' ? 2 : s.kind == 'r' || s.kind == 'g' ? SIDES[s.sides][2] * SIDES[s.sides][2] : 1;
        if (g.norm * makes > 8192) s.kind = "tszx"[below(4)];          // a gate makes at most 8192, so four of them stay in a word
        else g.norm *= makes;
        if (s.kind == 'c' || s.kind == 'o') s.b = (s.a + 1 + below(g.sites - 1)) % g.sites;
        if (s.kind == 'o') s.c = 3 - s.a - s.b;
        g.step[i] = s;
    }
    for (int i = 0; i < in_play; i++) g.order[i] = i;                 // which site stands where under the gate
    for (int i = in_play - 1; i > 0; i--) { int j = below(i + 1), t = g.order[i]; g.order[i] = g.order[j]; g.order[j] = t; }
    const int wide = 1 << g.sites, plain[3] = {0, 1, 2};
    for (int c = 0; c < wide; c++) {                                  // the table, a column at a time: the steps done on one address
        Amp col[8] = {{{0}}}; col[c].v[0] = 1;
        for (int i = 0; i < g.steps; i++) step(col, g.sites, g.step[i], plain);
        for (int r = 0; r < wide; r++) g.table[r][c] = col[r];
    }
    return g;
}

// ---------------------------------------------------------------- a journey written

static void whole_out(Buf *b, int64_t x) {
    if (x >= 0) addf(b, "%lld", (long long)x);
    else if (x == INT64_MIN) add(b, "0 - 9223372036854775807 - 1");
    else addf(b, "0 - %lld", (long long)-x);
}
static void amp_out(Buf *b, Amp x) { for (int i = 0; i < 4; i++) { add(b, ", "); whole_out(b, x.v[i]); } }

typedef struct { int bits, sites; uint64_t site[SITES][WORDS]; } Field;

// the sites laid under a gate in an order, or taken up again: the same instructions do both
static void sited(Buf *b, const Field *f, const int *order) {
    add(b, " ");
    for (int t = 0; t < f->sites; t++) for (int j = 0; j < WORDS; j++) if (f->site[order[t]][j]) {
        addf(b, " sited(%d, %d, ", t, j); whole_out(b, (int64_t)f->site[order[t]][j]); add(b, ")");
    }
    add(b, "\n");
}

// one journey of a holder: its name, the number it was drawn from, and one amplitude put wrong where wrong is set
static char *journey(const char *name, uint64_t from, int wrong, Buf *about) {
    static const int widths[] = {6, 64, 65, 128, 192, 256, 70, 127};
    drawn = from * UINT64_C(0xD1B54A32D192ED03) + 1;
    Field f = {0};
    f.bits = widths[from % (sizeof widths / sizeof *widths)];
    f.sites = f.bits > 128 ? 2 + below(2) : 2 + below(SITES - 1);
    for (int i = 0; i < f.sites; i++) for (;;) {
        int again = 0;
        for (int j = 0; j < WORDS; j++) {
            int in = f.bits - 64 * j;
            f.site[i][j] = in <= 0 ? 0 : in >= 64 ? draw() : draw() & ((UINT64_C(1) << in) - 1);
        }
        for (int o = 0; o < i; o++) again |= !memcmp(f.site[o], f.site[i], sizeof f.site[i]);
        if (!again) break;
    }
    const int gates = 2 + below(GATES - 1), wide = 1 << f.sites, whole = below(2);
    Gate g[GATES]; for (int i = 0; i < gates; i++) g[i] = gate_drawn(f.sites);
    int plain[SITES]; for (int i = 0; i < SITES; i++) plain[i] = i;

    Buf b = {0};
    addf(&b, "journey %s {\n  spans(%d)\n  weighed(1)\n", name, f.bits);
    for (int i = 0; i < gates; i++) {
        addf(&b, "  shaped(%d, %d, %lld)\n ", i, g[i].sites, (long long)g[i].norm);
        for (int r = 0; r < 1 << g[i].sites; r++) for (int c = 0; c < 1 << g[i].sites; c++) {
            Amp x = g[i].table[r][c]; if (!(x.v[0] | x.v[1] | x.v[2] | x.v[3])) continue;
            addf(&b, " given(%d, %d, %d", i, r, c); amp_out(&b, x); add(&b, ")");
        }
        add(&b, "\n");
    }
    add(&b, "  round {"); for (int i = 0; i < gates; i++) addf(&b, " sound(%d)", i); add(&b, " }\n");

    Amp row[1 << SITES]; memset(row, 0, sizeof row);
    sited(&b, &f, plain);
    add(&b, " ");
    if (whole) { int c = below(wide); row[c] = turned((Amp){{1, 0, 0, 0}}, below(8)); addf(&b, " lays(%d, %d", f.sites, c); amp_out(&b, row[c]); add(&b, ")"); }
    else for (int k = 1 + below(3); k > 0; k--) {
        int c = below(wide); Amp x = {{below(7) - 3, below(7) - 3, below(7) - 3, below(7) - 3}};
        row[c] = sum_of(row[c], x); addf(&b, " lays(%d, %d", f.sites, c); amp_out(&b, x); add(&b, ")");
    }
    add(&b, "\n");
    sited(&b, &f, plain);

    int64_t weight = 1; int left = wrong;
    for (int i = 0; i < gates; i++) {
        for (int k = 0; k < g[i].steps; k++) step(row, f.sites, g[i].step[k], g[i].order);
        weight *= g[i].norm;
        sited(&b, &f, g[i].order);
        addf(&b, "  acts(%d)\n  round {\n   ", i);
        for (int c = 0; c < wide; c++) {
            size_t x = 0; for (int t = 0; t < f.sites; t++) x |= (size_t)(c >> t & 1) << g[i].order[t];
            Amp said = row[x]; if (left && i == gates - 1 && c == wide - 1) { said.v[below(4)] += 1; left = 0; }
            addf(&b, " holds(%d, %d", f.sites, c); amp_out(&b, said); add(&b, ")");
            if (c % 4 == 3 && c + 1 < wide) add(&b, "\n   ");
        }
        addf(&b, "\n    clean(%lld)%s\n  }\n", (long long)weight, whole ? "  whole()" : "");
        sited(&b, &f, g[i].order);
    }
    add(&b, "}\n");
    if (about) { int steps = 0; for (int i = 0; i < gates; i++) steps += g[i].steps; addf(about, "sites of %d bits, %d of them, %d gates of %d steps", f.bits, f.sites, gates, steps); }
    return b.s;
}

int main(int argc, char **argv) {
    if (argc < 2) die("quantum GLEAN [NUMBER ...]");
    const char *glean = argv[1];
    char *text = slurp("examples/quantum.glean", NULL); if (!text) die("examples/quantum.glean cannot be read");
    char *first = strstr(text, "\njourney "); if (!first) die("examples/quantum.glean has no journey");
    while (first > text && strncmp(first, "\n/--", 4)) first--;         // the world and its laws: all that stands before the first journey
    char *world = keep(text, (size_t)(first - text) + 1);
    mkdirs(".build"); char *tmp = tempdir(".build");

    List from = {0};
    if (argc > 2) for (int i = 2; i < argc; i++) push(&from, argv[i]);
    else for (int i = 1; i <= 16; i++) push(&from, say("%d", i));
    Buf all = {0}; add(&all, world);
    List about = {0};
    for (size_t i = 0; i < from.n; i++) {
        Buf a = {0}; put(&a, "", 0);
        add(&all, "\n"); add(&all, journey(say("held%zu", i + 1), strtoull(from.v[i], NULL, 10), 0, &a));
        push(&about, a.s);
    }
    char *path = at_path(tmp, "held.glean"); spit_text(path, all.s);
    double t0 = now_ms(); Ran w = run(ARGV((char *)glean, "--run", path, "--walked"), (How){0});
    double t1 = now_ms(); Ran c = run(ARGV((char *)glean, "--run", path, "--coded"), (How){0});
    double t2 = now_ms();
    List said = lines(w.out), coded = lines(c.out);
    int gates = 0;
    for (size_t i = 0; i < from.n; i++) {
        const char *line = i < said.n ? said.v[i] : "nothing was said", *other = i < coded.n ? coded.v[i] : "";
        const int ok = !w.code && !c.code && starts(line, say("held%zu: ", i + 1)) && ends(line, ", returned") && !strcmp(line, other);
        told(ok, say("quantum: holder %s, %s: every amplitude as the steps leave it, walked and as code", from.v[i], about.v[i]));
        int n = 0; if (sscanf(strstr(about.v[i], "them, ") ? strstr(about.v[i], "them, ") + 6 : "", "%d", &n) == 1) gates += n;
    }
    if (bad) printf("walked:\n%s%s\nas code:\n%s%s\n", w.out, w.err, c.out, c.err);

    Buf lost = {0}; add(&lost, world); add(&lost, "\n"); add(&lost, journey("held1", strtoull(from.v[0], NULL, 10), 1, NULL));
    char *wrong = at_path(tmp, "lost.glean"); spit_text(wrong, lost.s);
    Ran l = run(ARGV((char *)glean, "--run", wrong, "--walked"), (How){0}), m = run(ARGV((char *)glean, "--run", wrong, "--coded"), (How){0});
    List lw = lines(l.out), lm = lines(m.out);
    const int gone = strstr(l.out, "held1: ") && strstr(l.out, ", LOST") && !strstr(l.out, ", returned")
                  && strstr(m.out, "held1: ") && strstr(m.out, ", LOST") && !strstr(m.out, ", returned")
                  && lw.n > 0 && lm.n > 0 && !strcmp(lw.v[0], lm.v[0]) && !strcmp(l.err, m.err);
    told(gone, "quantum: one amplitude put wrong by one, and the journey is lost, in the same words walked and as code");
    if (!gone) printf("walked, exit %d:\n%s%s\nas code, exit %d:\n%s%s\n", l.code, l.out, l.err, m.code, m.out, m.err);
    rmtree(tmp);
    if (!bad) printf("quantum: %zu journeys walked in %.2f s and as the machine's own code in %.2f s\n"
                     "quantum: %d gates that glean had not seen, from %zu holders, on sites of up to 256 bits, every amplitude as it was worked out another way\n",
                     from.n, (t1 - t0) / 1e3, (t2 - t1) / 1e3, gates, from.n);
    return bad > 0;
}
