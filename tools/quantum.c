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
// the numbers of an amplitude are not numbers of the machine. the holder keeps each in twelve words and works with all twelve, so
// a first state may be laid with numbers of two words and a run of gates may take them past three. it says the weight as the
// likelihoods of what it lays add up, word by word, and after every gate the journey says every word of every number each
// address has to hold, the word past the last as well, which is the sign. it says every word of the weight, and of one
// likelihood it works out by multiplying where glean adds products a word at a time. glean goes on the journey with its laws
// walked and with its laws done as the machine's own code. both have to say the same line and both have to return. so the gate
// glean was handed is the gate the steps make, amplitude for amplitude and word for word, on sites whose numbers run to 256
// bits. one journey with one word put wrong has to be lost, walked and as code, in the same words.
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

// a whole number here is twelve words, the least first, with its sign in every bit past its last. sums and products go
// round at twelve words, and a number that comes near them stops the holder
enum { LIMBS = 12 };
typedef struct { uint64_t w[LIMBS]; } Big;
static Big big(int64_t x) { Big b; b.w[0] = (uint64_t)x; for (int i = 1; i < LIMBS; i++) b.w[i] = x < 0 ? ~UINT64_C(0) : 0; return b; }
static Big plus(Big x, Big y) {
    unsigned __int128 c = 0;
    for (int i = 0; i < LIMBS; i++) { c += (unsigned __int128)x.w[i] + y.w[i]; x.w[i] = (uint64_t)c; c >>= 64; }
    return x;
}
static Big under(Big x) { for (int i = 0; i < LIMBS; i++) x.w[i] = ~x.w[i]; return plus(x, big(1)); }
static Big product(Big x, Big y) {
    Big z = {{0}};
    for (int i = 0; i < LIMBS; i++) {
        unsigned __int128 c = 0;
        for (int j = 0; i + j < LIMBS; j++) { c += (unsigned __int128)x.w[i] * y.w[j] + z.w[i + j]; z.w[i + j] = (uint64_t)c; c >>= 64; }
    }
    return z;
}
static int nothing(Big x) { for (int i = 0; i < LIMBS; i++) if (x.w[i]) return 0; return 1; }
static uint64_t sign_of(Big x) { return x.w[LIMBS - 1] >> 63 ? ~UINT64_C(0) : 0; }
// the words a number needs with its sign
static int words(Big x) { const uint64_t f = sign_of(x); int n = LIMBS; while (n > 1 && x.w[n - 1] == f && x.w[n - 2] >> 63 == (f & 1)) n--; return n; }
// the words a number without a sign needs: none for nothing
static int length(Big x) { int n = LIMBS; while (n > 0 && !x.w[n - 1]) n--; return n; }
static Big kept(Big x) { if (words(x) > LIMBS - 2) die("quantum: a number went past the twelve words the holder keeps"); return x; }

typedef struct { Big v[4]; } Amp;
static Amp sum_of(Amp x, Amp y) { for (int i = 0; i < 4; i++) x.v[i] = kept(plus(x.v[i], y.v[i])); return x; }
static Amp less(Amp x, Amp y) { for (int i = 0; i < 4; i++) x.v[i] = kept(plus(x.v[i], under(y.v[i]))); return x; }
static Amp turned(Amp x, int eighths) { for (; eighths > 0; eighths--) x = (Amp){{under(x.v[3]), x.v[0], x.v[1], x.v[2]}}; return x; }
static Amp times(Amp x, int64_t n) { for (int i = 0; i < 4; i++) x.v[i] = kept(product(x.v[i], big(n))); return x; }
static Amp one(void) { return (Amp){{big(1), big(0), big(0), big(0)}}; }
// the likelihood of an amplitude: its whole part, and its part in the root of two
static Big whole_part(Amp x) { Big a = big(0); for (int i = 0; i < 4; i++) a = plus(a, product(x.v[i], x.v[i])); return kept(a); }
static Big root_part(Amp x) { return kept(plus(product(x.v[0], plus(x.v[1], under(x.v[3]))), product(x.v[2], plus(x.v[1], x.v[3])))); }

// three sides of a right triangle in whole numbers: p/h and q/h are a turn
static const int64_t SIDES[3][3] = {{3, 4, 5}, {5, 12, 13}, {8, 15, 17}};

// a small step on the sites a, b and c of a gate, with the triangle of a turn by a fraction
typedef struct { char kind; int a, b, c, sides; } Step;
enum { SITES = 5, WORDS = 4, STEPS = 12, GATES = 14 };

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
        if (g.norm * makes > 8192) s.kind = "tszx"[below(4)];          // a gate makes at most 8192, so its own numbers are small
        else g.norm *= makes;
        if (s.kind == 'c' || s.kind == 'o') s.b = (s.a + 1 + below(g.sites - 1)) % g.sites;
        if (s.kind == 'o') s.c = 3 - s.a - s.b;
        g.step[i] = s;
    }
    for (int i = 0; i < in_play; i++) g.order[i] = i;                 // which site stands where under the gate
    for (int i = in_play - 1; i > 0; i--) { int j = below(i + 1), t = g.order[i]; g.order[i] = g.order[j]; g.order[j] = t; }
    const int wide = 1 << g.sites, plain[3] = {0, 1, 2};
    for (int c = 0; c < wide; c++) {                                  // the table, a column at a time: the steps done on one address
        Amp col[8]; for (int r = 0; r < 8; r++) col[r] = (Amp){{big(0), big(0), big(0), big(0)}}; col[c] = one();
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
// word h of the four numbers of an amplitude, as the machine holds them
static void amp_out(Buf *b, Amp x, int h) { for (int i = 0; i < 4; i++) { add(b, ", "); whole_out(b, (int64_t)x.v[i].w[h]); } }
// a number as lays takes it: every word with its sign, so a word from 2^63 up owes one to the next
static void digits(Big x, int n, int64_t *out) {
    for (int h = 0; h < n; h++) {
        out[h] = (int64_t)x.w[0];
        x = plus(x, under(big(out[h])));
        const uint64_t f = sign_of(x);
        for (int i = 0; i + 1 < LIMBS; i++) x.w[i] = x.w[i + 1];
        x.w[LIMBS - 1] = f;
    }
    if (!nothing(x)) die("quantum: the holder laid a number longer than its weight lets it be");
}
// an amplitude laid at an address, word by word
static void laid(Buf *b, int sites, int c, Amp x, int n) {
    int64_t d[4][LIMBS];
    for (int i = 0; i < 4; i++) digits(x.v[i], n, d[i]);
    for (int h = 0; h < n; h++) if (d[0][h] | d[1][h] | d[2][h] | d[3][h]) {
        addf(b, " lays(%d, %d, %d", sites, c, h);
        for (int i = 0; i < 4; i++) { add(b, ", "); whole_out(b, d[i][h]); }
        add(b, ")");
    }
}
// what a round says, a few instructions to a round
typedef struct { Buf *b; int n; } Round;
static void says(Round *r, const char *what) {
    if (r->n % 40 == 0) add(r->b, r->n ? "\n  }\n  round {\n   " : "  round {\n   ");
    else if (r->n % 4 == 0) add(r->b, "\n   ");
    add(r->b, " "); add(r->b, what); r->n++;
}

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
    const int wide = 1 << f.sites, whole = below(2), longer = !whole && below(2);
    const int gates = f.sites > 3 ? 2 + below(3) : 2 + below(GATES - 1);
    Gate g[GATES]; for (int i = 0; i < gates; i++) g[i] = gate_drawn(f.sites);
    int plain[SITES]; for (int i = 0; i < SITES; i++) plain[i] = i;

    // the first state: one address with an amplitude of size one, or a few addresses with numbers of one word or of two
    Amp row[1 << SITES], first[3]; int at[3], lays = 0;
    for (;;) {
        for (int c = 0; c < wide; c++) row[c] = (Amp){{big(0), big(0), big(0), big(0)}};
        lays = 0;
        if (whole) { at[0] = below(wide); first[0] = turned(one(), below(8)); row[at[0]] = first[0]; lays = 1; }
        else for (int k = 1 + below(3); k > 0; k--) {
            int c = below(wide); Amp x;
            for (int i = 0; i < 4; i++) {
                x.v[i] = big(below(7) - 3);
                if (longer && lays == 0) x.v[i] = plus(product(big((int64_t)(draw() >> below(40)) - (INT64_C(1) << 22)), big(INT64_C(1) << 40)), big((int64_t)(draw() >> 1)));
            }
            at[lays] = c; first[lays] = x; row[c] = sum_of(row[c], x); lays++;
        }
        Big all = big(0); for (int c = 0; c < wide; c++) all = plus(all, whole_part(row[c]));
        if (!nothing(all)) break;
    }
    Big weight = big(0), root = big(0);
    for (int c = 0; c < wide; c++) { weight = kept(plus(weight, whole_part(row[c]))); root = kept(plus(root, root_part(row[c]))); }
    const int balanced = nothing(root);                               // the likelihoods add up with no part in the root of two
    int heavy = length(weight), most = (heavy >> 1) + 1;

    Buf b = {0};
    addf(&b, "journey %s {\n  spans(%d)\n ", name, f.bits);
    for (int h = 0; h < heavy; h++) { addf(&b, " weighed(%d, ", h); whole_out(&b, (int64_t)weight.w[h]); add(&b, ")"); }
    add(&b, "\n");
    for (int i = 0; i < gates; i++) {
        addf(&b, "  shaped(%d, %d, %lld)\n ", i, g[i].sites, (long long)g[i].norm);
        for (int r = 0; r < 1 << g[i].sites; r++) for (int c = 0; c < 1 << g[i].sites; c++) {
            Amp x = g[i].table[r][c]; if (nothing(x.v[0]) && nothing(x.v[1]) && nothing(x.v[2]) && nothing(x.v[3])) continue;
            for (int k = 0; k < 4; k++) if (words(x.v[k]) > 1) die("quantum: a gate's own number went past a word");
            addf(&b, " given(%d, %d, %d", i, r, c); amp_out(&b, x, 0); add(&b, ")");
        }
        add(&b, "\n");
    }
    add(&b, "  round {"); for (int i = 0; i < gates; i++) addf(&b, " sound(%d)", i); add(&b, " }\n");

    sited(&b, &f, plain);
    add(&b, " ");
    for (int k = 0; k < lays; k++) laid(&b, f.sites, at[k], first[k], (heavy >> 1) + 1);
    add(&b, "\n");
    sited(&b, &f, plain);

    int left = wrong;
    for (int i = 0; i < gates; i++) {
        for (int k = 0; k < g[i].steps; k++) step(row, f.sites, g[i].step[k], g[i].order);
        weight = kept(product(weight, big(g[i].norm)));
        heavy = length(weight);
        const int words_now = (heavy >> 1) + 1;                       // the words of every number of an amplitude, as the weight makes them
        if (words_now > most) most = words_now;
        sited(&b, &f, g[i].order);
        addf(&b, "  acts(%d)\n", i);
        Round r = {&b, 0};
        for (int c = 0; c < wide; c++) {
            size_t x = 0; for (int t = 0; t < f.sites; t++) x |= (size_t)(c >> t & 1) << g[i].order[t];
            Amp said = row[x];
            for (int k = 0; k < 4; k++) if (words(said.v[k]) > words_now) die("quantum: the holder's amplitude is longer than its weight lets it be");
            if (left && i == gates - 1 && c == wide - 1) { int k = below(4); said.v[k] = plus(said.v[k], big(1)); left = 0; }
            for (int h = 0; h <= words_now; h++) {                    // every word, and the word past the last, which is the sign
                Buf one_word = {0}; addf(&one_word, "holds(%d, %d, %d", f.sites, c, h); amp_out(&one_word, said, h); add(&one_word, ")");
                says(&r, one_word.s);
            }
        }
        {                                                             // one likelihood, multiplied out here
            const int c = below(wide); size_t x = 0; for (int t = 0; t < f.sites; t++) x |= (size_t)(c >> t & 1) << g[i].order[t];
            const Big p = whole_part(row[x]), q = root_part(row[x]);
            for (int h = 0; h < 2 * words_now + 2; h++) {
                Buf one_word = {0}; addf(&one_word, "weighs(%d, %d, %d, ", f.sites, c, h); whole_out(&one_word, (int64_t)p.w[h]);
                add(&one_word, ", "); whole_out(&one_word, (int64_t)q.w[h]); add(&one_word, ")");
                says(&r, one_word.s);
            }
        }
        for (int h = 0; h <= heavy; h++) { Buf one_word = {0}; addf(&one_word, "clean(%d, ", h); whole_out(&one_word, (int64_t)weight.w[h]); add(&one_word, ")"); says(&r, one_word.s); }
        if (balanced) says(&r, "whole()");
        add(&b, "\n  }\n");
        sited(&b, &f, g[i].order);
    }
    add(&b, "}\n");
    if (about) { int steps = 0; for (int i = 0; i < gates; i++) steps += g[i].steps; addf(about, "sites of %d bits, %d of them, %d gates of %d steps, numbers of %d words", f.bits, f.sites, gates, steps, most); }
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
    int gates = 0, longest = 0;
    for (size_t i = 0; i < from.n; i++) {
        const char *line = i < said.n ? said.v[i] : "nothing was said", *other = i < coded.n ? coded.v[i] : "";
        const int ok = !w.code && !c.code && starts(line, say("held%zu: ", i + 1)) && ends(line, ", returned") && !strcmp(line, other);
        told(ok, say("quantum: holder %s, %s: every word as the steps leave it, walked and as code", from.v[i], about.v[i]));
        int most = 0; if (sscanf(strstr(about.v[i], "numbers of ") ? strstr(about.v[i], "numbers of ") + 11 : "", "%d", &most) == 1 && most > longest) longest = most;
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
    told(gone, "quantum: one word of one amplitude put wrong by one, and the journey is lost, in the same words walked and as code");
    if (!gone) printf("walked, exit %d:\n%s%s\nas code, exit %d:\n%s%s\n", l.code, l.out, l.err, m.code, m.out, m.err);
    rmtree(tmp);
    if (!bad) printf("quantum: %zu journeys walked in %.2f s and as the machine's own code in %.2f s\n"
                     "quantum: %d gates that glean had not seen, from %zu holders, on sites of up to 256 bits, numbers of up to %d words, every word as it was worked out another way\n",
                     from.n, (t1 - t0) / 1e3, (t2 - t1) / 1e3, gates, from.n, longest);
    return bad > 0;
}
