// limbs GLEAN [NUMBER ...]: numbers past a machine word that the laws under law/quantum have not seen, worked out another way.
//
// the laws under law/quantum keep a number as limbs of sixty-four bits, the least first, with a sign beside them where it has
// one. index.glean adds one and takes one away, coeff.glean adds, takes away and turns the four numbers of an amplitude,
// product.glean multiplies two numbers of any length, division.glean divides by a factor it is handed, restoring.glean does one
// step of a division by a number of any length, and binary-division.glean does the whole of it, quotient and remainder. their
// own journeys are cases written by hand. this tool is the other side.
// for every number it is given it draws numbers of nought to five limbs, with full limbs, empty limbs and limbs at the top bit
// among them so that carries and borrows run the whole length, and it works every answer out here in c, limb by limb, on a plain
// row. it writes journeys that lay the numbers, ask the law, and say what every limb of the answer has to be and that nothing
// is left beside it. glean goes on them with its laws walked and with its laws done as the machine's own code. both have to say
// the same lines and every journey has to return. one journey with one limb put wrong by one has to be lost both ways, in the
// same words. a file of laws that is not there is passed by, and no line is said for it.
#include "tool.h"
#include <stdarg.h>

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

// ---------------------------------------------------------------- a number: limbs with the least first, the last one not nought

enum { LIMBS = 8 };
typedef struct { int n, sign; uint64_t v[LIMBS]; } Num;

static void trim(Num *x) { while (x->n > 0 && !x->v[x->n - 1]) x->n--; if (!x->n) x->sign = 0; }

// a limb that makes work for a carry or a borrow: full, empty, one, the top bit, one under it, or anything
static uint64_t limb_drawn(void) {
    switch (below(8)) {
    case 0: return UINT64_MAX;
    case 1: return 0;
    case 2: return 1;
    case 3: return UINT64_C(1) << 63;
    case 4: return (UINT64_C(1) << 63) - 1;
    case 5: return UINT64_MAX - (uint64_t)below(3);
    default: return draw();
    }
}
static Num num_drawn(int most) {
    Num x = {0}; x.n = below(most + 1);
    for (int i = 0; i < x.n; i++) x.v[i] = limb_drawn();
    if (x.n && !x.v[x.n - 1]) x.v[x.n - 1] = 1 + (draw() >> below(64));
    x.sign = x.n ? below(2) : 0;
    return x;
}

static int greater(const Num *a, const Num *b) {            // 1, 0 or -1 as the limbs of a are more, the same or fewer
    if (a->n != b->n) return a->n > b->n ? 1 : -1;
    for (int i = a->n - 1; i >= 0; i--) if (a->v[i] != b->v[i]) return a->v[i] > b->v[i] ? 1 : -1;
    return 0;
}
static Num limbs_added(const Num *a, const Num *b) {
    Num r = {0}; unsigned carry = 0; const int n = a->n > b->n ? a->n : b->n;
    for (int i = 0; i < n; i++) {
        const unsigned __int128 s = (unsigned __int128)(i < a->n ? a->v[i] : 0) + (i < b->n ? b->v[i] : 0) + carry;
        r.v[i] = (uint64_t)s; carry = (unsigned)(s >> 64);
    }
    r.n = n; if (carry) r.v[r.n++] = 1;
    return r;
}
static Num limbs_less(const Num *a, const Num *b) {          // a has at least the limbs of b
    Num r = {0}; unsigned borrow = 0;
    for (int i = 0; i < a->n; i++) {
        const uint64_t y = i < b->n ? b->v[i] : 0, d = a->v[i] - y - borrow;
        borrow = a->v[i] < y || (a->v[i] == y && borrow);
        r.v[i] = d;
    }
    r.n = a->n; trim(&r);
    return r;
}
static Num sum(const Num *a, const Num *b) {
    Num r;
    if (a->sign == b->sign) { r = limbs_added(a, b); r.sign = a->sign; }
    else { const int o = greater(a, b); r = o >= 0 ? limbs_less(a, b) : limbs_less(b, a); r.sign = o >= 0 ? a->sign : b->sign; }
    trim(&r);
    return r;
}
static Num product(const Num *a, const Num *b) {
    Num r = {0};
    for (int i = 0; i < a->n; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < b->n; j++) {
            const unsigned __int128 t = (unsigned __int128)a->v[i] * b->v[j] + r.v[i + j] + carry;
            r.v[i + j] = (uint64_t)t; carry = (uint64_t)(t >> 64);
        }
        r.v[i + b->n] += carry;
    }
    r.n = a->n + b->n; r.sign = a->sign ^ b->sign; trim(&r);
    return r;
}
static Num one_more(const Num *a) {
    Num r = *a; int i = 0;
    while (i < r.n && r.v[i] == UINT64_MAX) r.v[i++] = 0;
    if (i == r.n) r.n++;
    r.v[i]++;
    return r;
}

// ---------------------------------------------------------------- a journey written

static void word_out(Buf *b, uint64_t x) {                  // a limb as a journey writes it: a number with a sign, counted round
    const int64_t s = (int64_t)x;
    if (s >= 0) addf(b, "%lld", (long long)s);
    else if (s == INT64_MIN) add(b, "0 - 9223372036854775807 - 1");
    else addf(b, "0 - %lld", (long long)-s);
}

// the laws of a file with its own journeys taken out: every block  journey name { ... }  goes, and the rest stands
static char *laws_of(const char *path) {
    char *text = slurp(path, NULL); if (!text) return NULL;
    Buf out = {0}; put(&out, "", 0);
    for (const char *p = text; *p; ) {
        if ((p == text || p[-1] == '\n') && !strncmp(p, "journey ", 8)) {
            int depth = 0; const char *q = p;
            for (; *q; q++) { if (*q == '{') depth++; else if (*q == '}' && !--depth) { q++; break; } }
            p = q;
            continue;
        }
        put(&out, p, 1); p++;
    }
    return out.s;
}

// law(a, b, c): the numbers of an instruction, each as a journey writes it
static void said_of(Buf *b, const char *law, int numbers, ...) {
    va_list ap; va_start(ap, numbers);
    addf(b, "%s(", law);
    for (int i = 0; i < numbers; i++) { if (i) add(b, ", "); word_out(b, va_arg(ap, uint64_t)); }
    add(b, ")");
    va_end(ap);
}
static void round_of(Buf *b, const char *law, int numbers, ...) {
    va_list ap; va_start(ap, numbers);
    addf(b, "  round { %s(", law);
    for (int i = 0; i < numbers; i++) { if (i) add(b, ", "); word_out(b, va_arg(ap, uint64_t)); }
    add(b, ") }\n");
    va_end(ap);
}
#define U(x) ((uint64_t)(x))

// index.glean: a number is laid, one is added some times, and every limb is read. then it is taken back and read again
static void counted(Buf *b, const char *name, int wrong) {
    Num x = {0}; x.n = below(6);
    const int full = x.n ? below(x.n + 1) : 0;                 // so many of the low limbs are full, and the carry runs through them
    for (int i = 0; i < x.n; i++) x.v[i] = i < full ? UINT64_MAX : limb_drawn();
    if (x.n && !x.v[x.n - 1]) x.v[x.n - 1] = 1 + (draw() >> below(64));
    const int times = 1 + below(3);
    addf(b, "journey %s {\n  ", name); said_of(b, "sized", 1, U(x.n)); add(b, "\n");
    for (int i = 0; i < x.n; i++) if (x.v[i]) { add(b, "  "); said_of(b, "loaded", 2, U(i), x.v[i]); add(b, "\n"); }
    Num y = x;
    for (int t = 0; t < times; t++) { y = one_more(&y); add(b, "  advances()\n"); }
    for (int i = 0; i <= y.n + 1 && i < LIMBS; i++) round_of(b, "checked", 3, U(i), (i < y.n ? y.v[i] : 0) + (wrong && !i), U(y.n));
    for (int t = 0; t < times; t++) add(b, "  back advances()\n");
    for (int i = 0; i <= y.n + 1 && i < LIMBS; i++) round_of(b, "checked", 3, U(i), i < x.n ? x.v[i] : 0, U(x.n));
    add(b, "}\n");
}

// coeff.glean: two numbers with their signs are laid on the first two lanes and added or taken away, and every limb of the
// answer is read with its length and its sign. then the law is taken back and nothing is left of the answer
static void summed(Buf *b, const char *name, int takes, int wrong) {
    Num x = num_drawn(5), y = num_drawn(5);
    switch (below(6)) {                                         // some pairs are made to cancel, or to borrow the whole way down
    case 0: y = x; y.sign = x.n ? !x.sign : 0; break;
    case 1: y = x; y.sign = x.n ? !x.sign : 0; if (y.n) { y.v[0] ^= 1; trim(&y); if (!y.n) y.sign = 0; } break;
    case 2: if (x.n > 1) { y = (Num){0}; y.n = 1; y.v[0] = 1; y.sign = !x.sign; for (int i = 0; i + 1 < x.n; i++) x.v[i] = 0; } break;
    default: break;
    }
    Num z = y; if (takes && z.n) z.sign = !z.sign;
    const Num r = sum(&x, &z);
    const int most = x.n > y.n ? x.n : y.n;
    addf(b, "journey %s {\n", name);
    for (int i = 0; i < most; i++) if ((i < x.n && x.v[i]) || (i < y.n && y.v[i])) {
        add(b, "  "); said_of(b, "places_digits", 5, U(i), i < x.n ? x.v[i] : 0, i < y.n ? y.v[i] : 0, U(0), U(0)); add(b, "\n");
    }
    add(b, "  "); said_of(b, "shapes", 3, U(0), U(x.n), U(x.sign)); add(b, "  "); said_of(b, "shapes", 3, U(1), U(y.n), U(y.sign)); add(b, "\n");
    addf(b, "  %s()\n", takes ? "subtracts_coefficients" : "sums_coefficients");
    round_of(b, "read_sum_shape", 3, U(r.n), U(0), U(r.sign));
    for (int i = 0; i <= most + 1; i++) round_of(b, "read_add_digit", 2, U(i), (i < r.n ? r.v[i] : 0) + (wrong && !i));
    round_of(b, "read_shape", 3, U(0), U(x.n), U(x.sign)); round_of(b, "read_shape", 3, U(1), U(y.n), U(y.sign));
    for (int i = 0; i < most; i++) round_of(b, "read_words", 5, U(i), i < x.n ? x.v[i] : 0, i < y.n ? y.v[i] : 0, U(0), U(0));
    addf(b, "  back %s()\n", takes ? "subtracts_coefficients" : "sums_coefficients");
    round_of(b, "read_sum_shape", 3, U(0), U(0), U(0));
    for (int i = 0; i <= most + 1; i++) round_of(b, "read_add_digit", 2, U(i), U(0));
    add(b, "}\n");
}

// coeff.glean: the four numbers of an amplitude are laid and turned to the amplitude that mirrors it: the second and the fourth
// change places, and all but the first change their sign where they are not nought
static void turned(Buf *b, const char *name, int wrong) {
    Num x[4]; int most = 0;
    for (int k = 0; k < 4; k++) { x[k] = num_drawn(4); if (x[k].n > most) most = x[k].n; }
    Num y[4] = {x[0], x[3], x[2], x[1]};
    for (int k = 1; k < 4; k++) if (y[k].n) y[k].sign = !y[k].sign;
    addf(b, "journey %s {\n", name);
    for (int i = 0; i < most; i++) {
        add(b, "  "); said_of(b, "places_digits", 5, U(i), i < x[0].n ? x[0].v[i] : 0, i < x[1].n ? x[1].v[i] : 0, i < x[2].n ? x[2].v[i] : 0, i < x[3].n ? x[3].v[i] : 0); add(b, "\n");
    }
    for (int k = 0; k < 4; k++) { add(b, "  "); said_of(b, "shapes", 3, U(k), U(x[k].n), U(x[k].sign)); add(b, "\n"); }
    add(b, "  conjugates()\n");
    for (int k = 0; k < 4; k++) round_of(b, "read_shape", 3, U(k), U(y[k].n), U(y[k].sign));
    for (int i = 0; i <= most; i++)
        round_of(b, "read_words", 5, U(i), (i < y[0].n ? y[0].v[i] : 0) + (wrong && !i), i < y[1].n ? y[1].v[i] : 0, i < y[2].n ? y[2].v[i] : 0, i < y[3].n ? y[3].v[i] : 0);
    add(b, "  back conjugates()\n");
    for (int k = 0; k < 4; k++) round_of(b, "read_shape", 3, U(k), U(x[k].n), U(x[k].sign));
    for (int i = 0; i <= most; i++)
        round_of(b, "read_words", 5, U(i), i < x[0].n ? x[0].v[i] : 0, i < x[1].n ? x[1].v[i] : 0, i < x[2].n ? x[2].v[i] : 0, i < x[3].n ? x[3].v[i] : 0);
    add(b, "}\n");
}

// division.glean: limbs are laid and divided by a factor of at most 2^32, the greatest limb first, and every limb of the
// quotient is read with its length and with what is left over. a factor of nought or past 2^32 is not taken, and nothing is
// written for it
static void divided(Buf *b, const char *name, int wrong) {
    const int n = below(6); uint64_t x[LIMBS] = {0}, q[LIMBS] = {0};
    for (int i = 0; i < n; i++) x[i] = limb_drawn();
    uint64_t by;
    switch (below(8)) {
    case 0: by = 1; break;
    case 1: by = UINT64_C(1) << 32; break;
    case 2: by = (UINT64_C(1) << 32) - 1; break;
    case 3: by = 2 + (uint64_t)below(30); break;
    case 4: by = wrong ? 3 : below(2) ? 0 : (UINT64_C(1) << 32) + 1 + (draw() >> below(32)); break;
    default: by = 1 + (draw() & UINT64_C(0xffffffff)); break;
    }
    const int taken = by > 0 && by <= (UINT64_C(1) << 32);
    uint64_t rest = 0;
    if (taken) for (int i = n - 1; i >= 0; i--) {
        const unsigned __int128 cur = ((unsigned __int128)rest << 64) | x[i];
        q[i] = (uint64_t)(cur / by); rest = (uint64_t)(cur % by);
    }
    addf(b, "journey %s {\n", name);
    for (int i = 0; i < n; i++) if (x[i]) { add(b, "  "); said_of(b, "places_source", 2, U(i), x[i]); add(b, "\n"); }
    int used = n; while (used > 0 && !q[used - 1]) used--;
    add(b, "  "); said_of(b, "sizes", 2, U(n), by); add(b, "\n  divides_words()\n");
    round_of(b, "read_division", 5, U(n), by, rest, U(taken), U(used));
    for (int i = 0; i <= n; i++) round_of(b, "read_division_digit", 3, U(i), i < n ? x[i] : 0, (i < n ? q[i] : 0) + (wrong && !i));
    add(b, "  back divides_words()\n");
    round_of(b, "read_division", 5, U(n), by, U(0), U(0), U(0));
    for (int i = 0; i <= n; i++) round_of(b, "read_division_digit", 3, U(i), i < n ? x[i] : 0, U(0));
    add(b, "}\n");
}

// product.glean: two numbers with their signs are laid and multiplied, every limb with every limb, and every limb of the
// product is read with its length and its sign. then the law is taken back and nothing is left of the product
static void multiplied(Buf *b, const char *name, int wrong) {
    Num x = num_drawn(4), y = num_drawn(4);
    if (!below(5)) { x.n = 1 + below(3); for (int i = 0; i < x.n; i++) x.v[i] = UINT64_MAX; y = x; y.sign = below(2); }   // full limbs by full limbs
    const Num r = product(&x, &y);
    const int most = x.n > y.n ? x.n : y.n;
    addf(b, "journey %s {\n", name);
    for (int i = 0; i < most; i++) if ((i < x.n && x.v[i]) || (i < y.n && y.v[i])) {
        add(b, "  "); said_of(b, "places", 3, U(i), i < x.n ? x.v[i] : 0, i < y.n ? y.v[i] : 0); add(b, "\n");
    }
    add(b, "  "); said_of(b, "sizes", 4, U(x.n), U(y.n), U(x.sign), U(y.sign)); add(b, "\n  multiplies()\n");
    round_of(b, "reads_shape", 7, U(x.n), U(y.n), U(x.sign), U(y.sign), U(r.n), U(r.sign), U(1));
    for (int i = 0; i <= x.n + y.n; i++)
        round_of(b, "reads_word", 4, U(i), i < x.n ? x.v[i] : 0, i < y.n ? y.v[i] : 0, (i < r.n ? r.v[i] : 0) + (wrong && !i));
    add(b, "  back multiplies()\n");
    round_of(b, "reads_shape", 7, U(x.n), U(y.n), U(x.sign), U(y.sign), U(0), U(0), U(0));
    for (int i = 0; i <= x.n + y.n; i++) round_of(b, "reads_word", 4, U(i), i < x.n ? x.v[i] : 0, i < y.n ? y.v[i] : 0, U(0));
    add(b, "}\n");
}

// restoring.glean: one step of a division by a number of any length. what is left so far is below the divisor. it is doubled,
// the next bit of the dividend comes in under it, and the divisor is taken away where it goes: the bit of the quotient says
// whether it went. a step whose remainder is not below the divisor, or whose bit is past one, is not taken
static void restored(Buf *b, const char *name, int wrong) {
    const int n = 1 + below(5);
    Num d = {0}, r = {0}; d.n = r.n = n;
    for (int i = 0; i < n; i++) { d.v[i] = limb_drawn(); r.v[i] = limb_drawn(); }
    if (below(3)) d.v[n - 1] |= UINT64_C(1) << (63 - below(64));           // most divisors stand in their top limb
    const int kind = wrong ? 0 : below(8);                                    // 6: the remainder is not below, 7: the bit is past one
    Num dt = d, rt = r; trim(&dt); trim(&rt);
    if (!dt.n) { d.v[0] = 1 + (draw() >> 1); dt = d; trim(&dt); }
    if (kind != 6 && greater(&rt, &dt) >= 0) {                                // bring what is left below the divisor
        for (int i = n - 1; i >= 0; i--) { if (r.v[i] > d.v[i]) r.v[i] = d.v[i]; }
        rt = r; trim(&rt);
        if (greater(&rt, &dt) >= 0) { Num one = {0}; one.n = 1; one.v[0] = 1; rt = limbs_less(&dt, &one); for (int i = 0; i < n; i++) r.v[i] = i < rt.n ? rt.v[i] : 0; }
    }
    if (kind == 6 && greater(&rt, &dt) < 0) { for (int i = 0; i < n; i++) r.v[i] = d.v[i]; rt = dt; }
    const uint64_t bit = kind == 7 ? 2 + (uint64_t)below(3) : (uint64_t)below(2);
    const int taken = bit <= 1 && greater(&rt, &dt) < 0;
    uint64_t out[LIMBS] = {0}; int goes = 0, used = 0;
    if (taken) {
        uint64_t moved[LIMBS] = {0}; uint64_t carry = bit;
        for (int i = 0; i < n; i++) { moved[i] = (r.v[i] << 1) | carry; carry = r.v[i] >> 63; }
        moved[n] = carry;
        Num m = {0}; m.n = n + 1; for (int i = 0; i <= n; i++) m.v[i] = moved[i]; trim(&m);
        goes = greater(&m, &dt) >= 0;
        const Num left = goes ? limbs_less(&m, &dt) : m;
        for (int i = 0; i < n; i++) out[i] = i < left.n ? left.v[i] : 0;
        used = left.n;
    }
    addf(b, "journey %s {\n", name);
    for (int i = 0; i < n; i++) if (r.v[i] || d.v[i]) { add(b, "  "); said_of(b, "places_words", 3, U(i), r.v[i], d.v[i]); add(b, "\n"); }
    add(b, "  "); said_of(b, "shapes_step", 2, U(n), bit); add(b, "\n  restores_bit()\n");
    round_of(b, "read_state", 5, U(n), bit, U(goes), U(used), U(taken));
    for (int i = 0; i <= n; i++) round_of(b, "read_digit", 4, U(i), i < n ? r.v[i] : 0, i < n ? d.v[i] : 0, (i < n ? out[i] : 0) + (wrong && !i));
    add(b, "  back restores_bit()\n");
    round_of(b, "read_state", 5, U(n), bit, U(0), U(0), U(0));
    for (int i = 0; i <= n; i++) round_of(b, "read_digit", 4, U(i), i < n ? r.v[i] : 0, i < n ? d.v[i] : 0, U(0));
    add(b, "}\n");
}

// binary-division.glean: a number of nought to four limbs is divided by a number of one to four limbs whose last limb is not
// nought, a bit at a time from the top, and every limb of the quotient and of what is left is read with their lengths. a
// divisor whose last limb is nought is not taken. what the law keeps while it works is read as nothing afterwards
static void lays_division(Buf *b, const char *name, const Num *numerator, const Num *divisor) {
    const int most = numerator->n > divisor->n ? numerator->n : divisor->n;
    addf(b, "journey %s {\n", name);
    for (int i = 0; i < most; i++) {
        const uint64_t amount = i < numerator->n ? numerator->v[i] : 0;
        const uint64_t factor = i < divisor->n ? divisor->v[i] : 0;
        if (amount || factor) {
            add(b, "  "); said_of(b, "lays_words", 3, U(i), amount, factor); add(b, "\n");
        }
    }
    add(b, "  ");
    said_of(b, "shapes_division", 2, U(numerator->n), U(divisor->n));
    add(b, "\n");
}

static void divided_whole(Buf *b, const char *name, int wrong) {
    const int n = below(5), m = 1 + below(4);
    Num x = {0}, d = {0}; x.n = n; d.n = m;
    for (int i = 0; i < n; i++) x.v[i] = limb_drawn();
    for (int i = 0; i < m; i++) d.v[i] = limb_drawn();
    const int taken = wrong || below(8) != 0;
    if (taken) { if (!d.v[m - 1]) d.v[m - 1] = 1 + (draw() >> below(64)); } else d.v[m - 1] = 0;
    if (taken && n >= m && !below(3)) for (int i = m; i < n; i++) x.v[i] = i == n - 1 ? 1 : 0;      // a quotient with noughts in it
    Num q = {0}, r = {0};
    if (taken) for (int i = 64 * n - 1; i >= 0; i--) {
        uint64_t carry = (x.v[i / 64] >> (i % 64)) & 1;
        for (int k = 0; k <= m && k < LIMBS; k++) { const uint64_t top = r.v[k] >> 63; r.v[k] = (r.v[k] << 1) | carry; carry = top; }
        r.n = m + 1; trim(&r);
        if (greater(&r, &d) >= 0) { r = limbs_less(&r, &d); q.v[i / 64] |= UINT64_C(1) << (i % 64); }
    }
    q.n = n; trim(&q); trim(&r);
    const int most = n > m ? n : m;
    lays_division(b, name, &x, &d);
    add(b, "  divides_full()\n");
    round_of(b, "reads_full_shape", 5, U(n), U(m), U(taken ? q.n : 0), U(taken ? r.n : 0), U(taken));
    for (int i = 0; i <= most; i++)
        round_of(b, "reads_full_word", 5, U(i), i < n ? x.v[i] : 0, i < m ? d.v[i] : 0, (i < q.n ? q.v[i] : 0) + (wrong && !i), i < r.n ? r.v[i] : 0);
    round_of(b, "reads_full_scratch", 1, U((64 * n + 1) * m));
    add(b, "  back divides_full()\n");
    round_of(b, "reads_full_shape", 5, U(n), U(m), U(0), U(0), U(0));
    for (int i = 0; i <= most; i++) round_of(b, "reads_full_word", 5, U(i), i < n ? x.v[i] : 0, i < m ? d.v[i] : 0, U(0), U(0));
    round_of(b, "reads_full_scratch", 1, U((64 * n + 1) * m));
    add(b, "}\n");
}

// the expected signed quotient is drawn first. multiplying it by a positive divisor
// makes an exact input. one more in magnitude makes a remainder of one.
static void divided_signed(Buf *b, const char *name, int exact, int negative) {
    Num quotient = num_drawn(3), divisor = num_drawn(3);
    if (!divisor.n || (divisor.n == 1 && divisor.v[0] < 2)) {
        divisor.n = 1;
        divisor.v[0] = 2;
    }
    divisor.sign = 0;
    quotient.sign = quotient.n && negative;
    Num numerator = product(&quotient, &divisor);
    if (!exact) {
        numerator = one_more(&numerator);
        numerator.sign = negative;
    }

    lays_division(b, name, &numerator, &divisor);
    add(b, "  "); said_of(b, "lays_division_sign", 1, U(numerator.sign));
    add(b, "\n  divides_signed_exact()\n");
    round_of(b, "reads_signed_division_shape", 4, U(numerator.sign), U(exact ? quotient.n : 0),
             U(exact ? quotient.sign : 0), U(exact));
    for (int i = 0; i <= numerator.n; i++)
        round_of(b, "reads_signed_division_word", 2, U(i), exact && i < quotient.n ? quotient.v[i] : 0);
    round_of(b, "reads_full_shape", 5, U(numerator.n), U(divisor.n), U(0), U(0), U(0));
    const int most = numerator.n > divisor.n ? numerator.n : divisor.n;
    for (int i = 0; i < most; i++)
        round_of(b, "reads_full_word", 5, U(i), i < numerator.n ? numerator.v[i] : 0,
                 i < divisor.n ? divisor.v[i] : 0, U(0), U(0));
    const uint64_t work = U((64 * numerator.n + 1) * divisor.n);
    round_of(b, "reads_full_scratch", 1, work);
    add(b, "  back divides_signed_exact()\n");
    round_of(b, "reads_signed_division_shape", 4, U(numerator.sign), U(0), U(0), U(0));
    for (int i = 0; i <= numerator.n; i++)
        round_of(b, "reads_signed_division_word", 2, U(i), U(0));
    round_of(b, "reads_full_scratch", 1, work);
    add(b, "}\n");
}

// ---------------------------------------------------------------- a file of laws, gone on both ways

typedef struct { const char *file, *what; int each; } Held;
static const Held HELD[] = {
    {"index.glean",    "counts on and back through carries of nought to five limbs", 4},
    {"coeff.glean",    "sums, differences and turnings of numbers of nought to five limbs with their signs", 6},
    {"product.glean",  "products of numbers of nought to four limbs with their signs", 4},
    {"division.glean", "divisions of nought to five limbs by a factor of at most 2^32", 4},
    {"restoring.glean", "steps of a division by a number of one to five limbs", 4},
    {"binary-division.glean", "divisions and exact signed reductions past a machine word", 4},
};

static void journeys_of(Buf *b, size_t file, uint64_t from, size_t holder, int wrong) {
    drawn = from * UINT64_C(0x2545F4914F6CDD1D) + file + 1;
    for (int k = 0; k < HELD[file].each; k++) {
        char *name = say("held%zu_%d", holder + 1, k + 1);
        const int w = wrong && !k;
        if (file == 0) counted(b, name, w);
        else if (file == 1) { if (k < 4) summed(b, name, k & 1, w); else turned(b, name, w); }
        else if (file == 2) multiplied(b, name, w);
        else if (file == 3) divided(b, name, w);
        else if (file == 4) restored(b, name, w);
        else if (k < 2) divided_whole(b, name, w);
        else divided_signed(b, name, k == 2, (int)(holder & 1));
        if (wrong) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) die("limbs GLEAN [NUMBER ...]");
    const char *glean = argv[1];
    List from = {0};
    if (argc > 2) for (int i = 2; i < argc; i++) push(&from, argv[i]);
    else for (int i = 1; i <= 16; i++) push(&from, say("%d", i));
    mkdirs(".build"); char *tmp = tempdir(".build");
    int files = 0, asked = 0; double walked = 0, coded = 0;
    for (size_t f = 0; f < sizeof HELD / sizeof *HELD; f++) {
        char *laws = laws_of(say("law/quantum/%s", HELD[f].file));
        if (!laws) continue;
        files++;
        Buf all = {0}; add(&all, laws);
        for (size_t i = 0; i < from.n; i++) { add(&all, "\n"); journeys_of(&all, f, strtoull(from.v[i], NULL, 10), i, 0); }
        char *path = at_path(tmp, say("held_%s", HELD[f].file)); spit_text(path, all.s);
        double t0 = now_ms(); Ran w = run(ARGV((char *)glean, "--run", path, "--walked"), (How){0});
        double t1 = now_ms(); Ran c = run(ARGV((char *)glean, "--run", path, "--coded"), (How){0});
        double t2 = now_ms(); walked += t1 - t0; coded += t2 - t1;
        List said = lines(w.out), other = lines(c.out);
        const size_t want = from.n * (size_t)HELD[f].each;
        int ok = !w.code && !c.code && said.n > want && other.n > want;
        for (size_t i = 0; ok && i < want; i++) ok = starts(said.v[i], "held") && ends(said.v[i], ", returned") && !strcmp(said.v[i], other.v[i]);
        told(ok, say("limbs: %s, %zu %s: every limb as it was worked out another way, walked and as code", HELD[f].file, want, HELD[f].what));
        if (!ok) printf("walked, exit %d:\n%s%s\nas code, exit %d:\n%s%s\n", w.code, w.out, w.err, c.code, c.out, c.err);
        else asked += (int)want;

        Buf lost = {0}; add(&lost, laws); add(&lost, "\n"); journeys_of(&lost, f, strtoull(from.v[0], NULL, 10), 0, 1);
        char *wrong = at_path(tmp, say("lost_%s", HELD[f].file)); spit_text(wrong, lost.s);
        Ran l = run(ARGV((char *)glean, "--run", wrong, "--walked"), (How){0}), m = run(ARGV((char *)glean, "--run", wrong, "--coded"), (How){0});
        List lw = lines(l.out), lm = lines(m.out);
        const int gone = strstr(l.out, "held1_1: ") && strstr(l.out, ", LOST") && !strstr(l.out, ", returned")
                      && strstr(m.out, "held1_1: ") && strstr(m.out, ", LOST") && !strstr(m.out, ", returned")
                      && lw.n > 0 && lm.n > 0 && !strcmp(lw.v[0], lm.v[0]) && !strcmp(l.err, m.err);
        told(gone, say("limbs: %s, one limb put wrong by one, and the journey is lost, in the same words walked and as code", HELD[f].file));
        if (!gone) printf("walked, exit %d:\n%s%s\nas code, exit %d:\n%s%s\n", l.code, l.out, l.err, m.code, m.out, m.err);
    }
    rmtree(tmp);
    if (!files) told(0, "limbs: no file of laws was found under law/quantum");
    if (!bad) printf("limbs: %d journeys walked in %.2f s and as the machine's own code in %.2f s\n"
                     "limbs: %d answers past a machine word that glean had not seen, from %zu holders and %d files of laws, every limb as it was worked out another way\n",
                     asked, walked / 1e3, coded / 1e3, asked, from.n, files);
    return bad > 0;
}
