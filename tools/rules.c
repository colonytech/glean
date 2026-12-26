// rules: the line of a journey, worked from the rules alone.
//
// the machine says one line of a journey: how many instructions it did and what it saw. that line is made of where the worlds
// stand after each instruction, and where they stand is a matter of rules that fit on a page: the key of a name, the word a
// place comes to, the root of the nest, the step of the cursor, and what a crossing of touch lays. the internet-draft of glean
// states them. this tool uses none of the machine. it lays eight small programs by hand, does their laws in plain steps written
// here, and works the line out from those rules. then it asks glean for the line of the same programs, and the two have to be the
// same line. two of the eight stand on the ports. they are worked with nothing on touch, and again with the glass the draft gives.
//
// the draft is kept beside the language, under docs/ietf. every whole program it writes is taken out of it as it stands and
// handed to glean, a folder file by file, and each journey among them has to say the lines the draft states under it.
#include "tool.h"
#include <inttypes.h>

typedef uint64_t W;
static W mix(W h, W v) { W t = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return t ^ (t >> 29); }
// the key of a name: every character in turn
static W key(const char *s) { W h = UINT64_C(14695981039346656037); for (; *s; s++) h = (h ^ (unsigned char)*s) * UINT64_C(1099511628211); return h; }
// what a laid place comes to: nothing where it holds nothing
static W laid(W world, W offset, W raw) { return raw ? mix(mix(world, offset), raw) : 0; }

// the cursor: a root, a clock, and what was seen
static W root, clock_, seen;
static void begin(void) { root = clock_ = seen = 0; }
static void step(W stands) { root = stands; clock_++; seen += mix(mix(1, root), clock_); }

// ---------------------------------------------------------------- the nest: its registers, with places at any address

enum { PLACES = 1024, X = 0, POST, SHADE, PITCH };
static struct { int of; W at, is; } nest[PLACES]; static size_t places;
static W *nest_place(int of, W at) {
    for (size_t i = 0; i < places; i++) if (nest[i].of == of && nest[i].at == at) return &nest[i].is;
    if (places == PLACES) die("rules: the nest of this tool holds %d places", PLACES);
    nest[places].of = of; nest[places].at = at; nest[places].is = 0;
    return &nest[places++].is;
}
static W nest_read(int of, W at) { for (size_t i = 0; i < places; i++) if (nest[i].of == of && nest[i].at == at) return nest[i].is; return 0; }
// a block of eight places: nothing where all eight are nothing
static W block(int of, W b) {
    W w[8] = {0}, any = 0;
    for (size_t i = 0; i < places; i++) if (nest[i].of == of && nest[i].at >> 3 == b) { w[nest[i].at & 7] = nest[i].is; any |= nest[i].is; }
    if (!any) return 0;
    W h = UINT64_C(0x243F6A8885A308D3);
    for (int i = 0; i < 8; i++) h = mix(h, w[i]);
    return h | 1;
}
static int holds(int of, W from, unsigned depth) {       // whether any place under a tree holds something
    for (size_t i = 0; i < places; i++) if (nest[i].of == of && nest[i].is && (nest[i].at >> 3) >> depth == from >> depth) return 1;
    return 0;
}
// a tree of blocks: its two halves, or nothing where both are nothing
static W tree(int of, W from, unsigned depth) {
    if (!holds(of, from, depth)) return 0;
    if (!depth) return block(of, from);
    const W lo = tree(of, from, depth - 1), hi = tree(of, from + (UINT64_C(1) << (depth - 1)), depth - 1);
    return lo || hi ? mix(mix(UINT64_C(0x13198A2E03707344), lo), hi) | 1 : 0;
}
// what a register of the nest brings to the root: nothing where it holds nothing
static W nest_root(int of, const char *name) {
    W far = 0; int any = 0;
    for (size_t i = 0; i < places; i++) if (nest[i].of == of && nest[i].is) { any = 1; if (nest[i].at >> 3 > far) far = nest[i].at >> 3; }
    if (!any) return 0;
    unsigned depth = 0;
    while (depth < 61 && far >> depth) depth++;
    return mix(mix(mix(UINT64_C(0x082EFA98EC4E6C89), key(name)), depth), tree(of, 0, depth)) | 1;
}

// ---------------------------------------------------------------- eight journeys, by hand

// one: place, word, turned and off, eight bytes each, at 0, 8, 16 and 24
static struct { int64_t place, word, turned, off; } one;
static W one_stands(void) { const W k = key("one"); return laid(k, 0, (W)one.place) ^ laid(k, 8, (W)one.word) ^ laid(k, 16, (W)one.turned) ^ laid(k, 24, (W)one.off); }
static void figure(void) { one.turned -= one.word; one.place += one.word; one.turned -= one.place; one.place -= one.word; one.turned -= one.place; }
static void figure_back(void) { one.turned += one.place; one.place += one.word; one.turned += one.place; one.place -= one.word; one.turned += one.word; }
static void reads(int64_t p, int64_t w, int64_t d) { one.off ^= (one.place ^ p) | (one.word ^ w) | (one.turned ^ d); }
static char *figured(void) {
    memset(&one, 0, sizeof one); begin();
    one.place += 4; one.word += 29; one.turned += 67; step(one_stands());
    figure(); step(one_stands());
    reads(4, 29, 1); step(one_stands());
    figure_back(); step(one_stands());
    reads(4, 29, 67); step(one_stands());
    figure(); step(one_stands());                 // the lent figure leaves what the figure leaves
    reads(4, 29, 1); step(one_stands());
    figure_back(); step(one_stands());
    figure(); step(one_stands());
    return say("figured: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// cursor: a root, two children and off, eight bytes each, at 0, 8, 16 and 24
static struct { W root, child[2], off; } cur;
static W cur_stands(void) { const W k = key("cursor"); return laid(k, 0, cur.root) ^ laid(k, 8, cur.child[0]) ^ laid(k, 16, cur.child[1]) ^ laid(k, 24, cur.off); }
static char *crossed(void) {
    memset(&cur, 0, sizeof cur); begin();
    cur.root += 29; cur.child[0] += 4; cur.child[1] += 67; step(cur_stands());
    cur.root ^= cur.child[1]; { const W t = cur.child[0]; cur.child[0] = cur.child[1]; cur.child[1] = t; } step(cur_stands());
    cur.off ^= (cur.root ^ 94) | (cur.child[0] ^ 67) | (cur.child[1] ^ 4); step(cur_stands());
    return say("crossed: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// heap: count and sum in the cursor at 0 and 8, and x in the nest
static struct { W count; int64_t sum; } heap;
static W heap_stands(void) { const W k = key("heap"); return laid(k, 0, heap.count) ^ laid(k, 8, (W)heap.sum) ^ nest_root(X, "x"); }
static void lay(int64_t value) { *nest_place(X, heap.count) += (W)value; heap.count++; }
static char *heaped(void) {
    memset(&heap, 0, sizeof heap); places = 0; begin();
    for (int64_t k = 0; k < 100; k++) { lay(k * k - 50); step(heap_stands()); }
    for (W v = 0; v < heap.count; v++) heap.sum += (int64_t)nest_read(X, v);
    step(heap_stands());
    *nest_place(X, UINT64_C(1099511627776)) ^= (heap.count ^ 100) | ((W)heap.sum ^ 323350); step(heap_stands());
    lay(-1); step(heap_stands());
    return say("heaped: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// ---------------------------------------------------------------- touch: the glass of the draft, and what a crossing lays

enum { POINTS = 16, WORDS = 4, DATES = 64 };
// plane d of the glass. point f is nothing before date f. from then it is down for twenty-four dates, moving, and stays where it
// last was. its third word is its name, and its fourth is odd while it is down
static void glass(int64_t d, int32_t p[POINTS][WORDS]) {
    memset(p, 0, sizeof(int32_t) * POINTS * WORDS);
    for (int32_t f = 0; f < POINTS && d >= 0; f++) {
        if (d < f) continue;
        const int down = d < f + 24; const int32_t t = down ? (int32_t)d - f : 23;
        p[f][0] = f == 13 ? 256 * (20 - 3 * t) : f == 14 ? 256 * (110 + 2 * t) + 128 : 256 * (5 + 7 * f + 3 * t) + 16 * f + 5 * t;
        p[f][1] = f == 15 ? 256 * (60 + t) : 256 * (2 + 4 * f + t) + 9 * t;
        p[f][2] = 100 + f;
        p[f][3] = 640 + 65536 * f + (down ? 1 : 2);
    }
}
// a crossing of touch on the way out. the register is brought to the plane of the date: it is taken in spans of forty-eight bytes,
// twelve places, and wherever a span differs from the plane one instruction lays the difference and the cursor steps
static void touch(int32_t at[POINTS][WORDS], int64_t d, int with, W (*stands)(void)) {
    int32_t to[POINTS][WORDS]; glass(with ? d : -1, to);
    int32_t *a = &at[0][0], *b = &to[0][0];
    for (int from = 0; from < POINTS * WORDS; from += 12) {
        const int till = from + 12 < POINTS * WORDS ? from + 12 : POINTS * WORDS;
        int differs = 0; for (int i = from; i < till; i++) differs |= a[i] != b[i];
        if (!differs) continue;
        for (int i = from; i < till; i++) a[i] ^= a[i] ^ b[i];
        step(stands());
    }
}
static char *glass_file(const char *dir) {       // the planes of the glass as a device holds them, least significant byte first
    Buf b = {0};
    for (int64_t d = 0; d < DATES; d++) {
        int32_t p[POINTS][WORDS]; glass(d, p);
        for (int f = 0; f < POINTS; f++) for (int k = 0; k < WORDS; k++) for (int i = 0; i < 4; i++) { const char c = (char)((uint32_t)p[f][k] >> (8 * i)); put(&b, &c, 1); }
    }
    char *file = at_path(dir, "glass.planes"); spit(file, b.s, b.n);
    return file;
}

// stage: the light at 0, the glass at 36864, the air at 37120 and off at 40320
static struct { uint32_t light[72][128]; int32_t glass[POINTS][WORDS]; int16_t air[800][2]; int64_t off; } stage;
static W stage_stands(void) {
    const W k = key("stage"); W all = laid(k, 40320, (W)stage.off);
    for (W y = 0; y < 72; y++) for (W x = 0; x < 128; x++) all ^= laid(k, 4 * (y * 128 + x), stage.light[y][x]);
    for (W f = 0; f < POINTS; f++) for (W j = 0; j < WORDS; j++) all ^= laid(k, 36864 + 4 * (f * WORDS + j), (uint32_t)stage.glass[f][j]);
    for (W i = 0; i < 800; i++) for (W c = 0; c < 2; c++) all ^= laid(k, 37120 + 2 * (i * 2 + c), (uint16_t)stage.air[i][c]);
    return all;
}
static void leave(void) {
    for (int f = 0; f < POINTS; f++) {
        const int32_t x = stage.glass[f][0], y = stage.glass[f][1];
        if ((stage.glass[f][3] & 1) == 1 && x >= 0 && y >= 0 && (x >> 8) < 128 && (y >> 8) < 72) stage.light[y >> 8][x >> 8] ^= UINT32_C(1023) << (10 * (f % 3));
    }
}
static void sing(int64_t t, int way) {
    for (int f = 0; f < POINTS; f++) {
        const int32_t y = stage.glass[f][1];
        if ((stage.glass[f][3] & 1) != 1 || y < 0 || (y >> 8) >= 72) continue;
        const int64_t half = 24 + (y >> 8);
        for (int64_t k = 0; k < 800; k++) stage.air[k][f % 2] = (int16_t)(stage.air[k][f % 2] + way * ((((t * 800 + k) / half) & 1) == 1 ? 1200 : -1200));
    }
}
static char *played(int with) {
    memset(&stage, 0, sizeof stage); begin();
    for (int64_t t = 0; t < 48; t++) {
        touch(stage.glass, t, with, stage_stands);
        leave(); step(stage_stands());
        sing(t, 1); step(stage_stands());
        sing(t, -1); step(stage_stands());
        stage.off ^= stage.air[t][0] | stage.air[t][1]; step(stage_stands());
        stage.off ^= stage.air[799 - t][0] | stage.air[799 - t][1]; step(stage_stands());
    }
    return say("played: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// bridge: two worlds and one nest. deck has the light at 0, the glass at 9216, the air at 9472 and off at 10272. mind has met at 0.
// post, shade and pitch are of the nest, and both worlds reach them
static struct { uint32_t light[36][64]; int32_t glass[POINTS][WORDS]; int16_t air[400]; int64_t off; } deck;
static int64_t met;
static W bridge_stands(void) {
    const W k = key("deck"); W all = laid(k, 10272, (W)deck.off) ^ laid(key("mind"), 0, (W)met);
    for (W y = 0; y < 36; y++) for (W x = 0; x < 64; x++) all ^= laid(k, 4 * (y * 64 + x), deck.light[y][x]);
    for (W f = 0; f < POINTS; f++) for (W j = 0; j < WORDS; j++) all ^= laid(k, 9216 + 4 * (f * WORDS + j), (uint32_t)deck.glass[f][j]);
    for (W i = 0; i < 400; i++) all ^= laid(k, 9472 + 2 * i, (uint16_t)deck.air[i]);
    return all ^ nest_root(POST, "post") ^ nest_root(SHADE, "shade") ^ nest_root(PITCH, "pitch");
}
static void hand(int f, int64_t way) {
    if ((deck.glass[f][3] & 1) != 1) return;
    *nest_place(POST, 3 * (W)f) += (W)way;
    *nest_place(POST, 3 * (W)f + 1) += (W)(way * (deck.glass[f][0] >> 8));
    *nest_place(POST, 3 * (W)f + 2) += (W)(way * (deck.glass[f][1] >> 8));
}
static void think(int f, int64_t way) {
    const int64_t there = (int64_t)nest_read(POST, 3 * (W)f), x = (int64_t)nest_read(POST, 3 * (W)f + 1), y = (int64_t)nest_read(POST, 3 * (W)f + 2);
    if (there != 1 || x < 0 || x >= 64 || y < 0 || y >= 36) return;
    *nest_place(SHADE, (W)((y >> 2) * 16 + (x >> 2))) += (W)(way * 61 * (f + 1));
    *nest_place(PITCH, 0) += (W)(way * (20 + y));
    met += way;
}
static void paint(void) {
    for (int y = 0; y < 36; y++) for (int x = 0; x < 64; x++) {
        const int64_t v = (int64_t)nest_read(SHADE, (W)((y >> 2) * 16 + (x >> 2)));
        deck.light[y][x] ^= (uint32_t)((v & 1023) | ((v * 5) & 1023) << 10 | ((v * 11) & 1023) << 20);
    }
}
static void sounds(int64_t t, int way) {
    const int64_t h = (int64_t)nest_read(PITCH, 0);
    for (int64_t k = 0; k < 400; k++) deck.air[k] = (int16_t)(deck.air[k] + way * (h == 0 ? 0 : (((t * 400 + k) / h) & 1) == 1 ? 900 : -900));
}
static void empty(W a) { deck.off ^= (int64_t)(nest_read(POST, a) | nest_read(SHADE, a) | nest_read(PITCH, a)); }
static char *bridged(int with) {
    memset(&deck, 0, sizeof deck); met = 0; places = 0; begin();
    for (int64_t t = 0; t < 32; t++) {
        touch(deck.glass, t, with, bridge_stands);
        for (int f = 0; f < POINTS; f++) { hand(f, 1); step(bridge_stands()); }
        for (int f = 0; f < POINTS; f++) { think(f, 1); step(bridge_stands()); }
        paint(); step(bridge_stands());
        sounds(t, 1); step(bridge_stands());
        sounds(t, -1); step(bridge_stands());
        paint(); step(bridge_stands());
        for (int f = 0; f < POINTS; f++) { think(15 - f, -1); step(bridge_stands()); }
        for (int f = 0; f < POINTS; f++) { hand(15 - f, -1); step(bridge_stands()); }
        for (W a = 0; a < 48; a++) { empty(a); step(bridge_stands()); }
        empty(143); step(bridge_stands());
    }
    return say("crossed: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// shared: one part in two worlds. tall has place, word, turned and off, eight bytes each, at 0, 8, 16 and 24. low has place and word,
// two bytes each, at 0 and 2, and turned and off, four bytes each, at 4 and 8. the part lays place and word on a wire
static struct { int64_t place, word, turned, off; } tall;
static struct { int16_t place, word; int32_t turned, off; } low;
static W shared_stands(void) {
    const W k = key("tall"), l = key("low");
    return laid(k, 0, (W)tall.place) ^ laid(k, 8, (W)tall.word) ^ laid(k, 16, (W)tall.turned) ^ laid(k, 24, (W)tall.off)
         ^ laid(l, 0, (uint16_t)low.place) ^ laid(l, 2, (uint16_t)low.word) ^ laid(l, 4, (uint32_t)low.turned) ^ laid(l, 8, (uint32_t)low.off);
}
static char *shared(void) {
    memset(&tall, 0, sizeof tall); memset(&low, 0, sizeof low); begin();
    tall.place += 4; tall.word += 29; tall.turned += 67; step(shared_stands());
    { tall.turned -= tall.word; const int64_t wire = tall.place + tall.word; tall.turned -= wire; tall.turned -= tall.place; } step(shared_stands());
    tall.off ^= (tall.place ^ 4) | (tall.word ^ 29) | (tall.turned ^ 1); step(shared_stands());
    low.place = (int16_t)(low.place + 4); low.word = (int16_t)(low.word + 29); low.turned += 67; step(shared_stands());
    { low.turned -= low.word; const int32_t wire = low.word + low.place; low.turned -= wire; low.turned -= low.place; } step(shared_stands());
    low.off ^= (low.place ^ 4) | (low.word ^ 29) | (low.turned ^ 1); step(shared_stands());
    return say("shared: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// far: sum, last and off in the cursor at 0, 8 and 16, and x in the nest. the first law lays four places across 2^31, and the second
// counts 2^31 + 2 places and takes up the two past 2^31 - 1. what it comes to is worked out here without counting them
static struct { int64_t sum, last, off; } far;
static W far_stands(void) { const W k = key("far"); return laid(k, 0, (W)far.sum) ^ laid(k, 8, (W)far.last) ^ laid(k, 16, (W)far.off) ^ nest_root(X, "x"); }
static char *passed(void) {
    memset(&far, 0, sizeof far); places = 0; begin();
    for (int64_t k = 0; k < 4; k++) *nest_place(X, (W)(INT64_C(2147483646) + k)) += (W)(k + 1);
    step(far_stands());
    far.sum += INT64_C(2147483648) + INT64_C(2147483649); far.last += 2; step(far_stands());
    far.off ^= (far.sum ^ INT64_C(4294967297)) | (far.last ^ 2) | ((int64_t)nest_read(X, UINT64_C(2147483648)) ^ 3) | ((int64_t)nest_read(X, UINT64_C(2147483649)) ^ 4); step(far_stands());
    return say("passed: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// asks: said, five places of eight bytes at 0 to 32, and off at 40. its fns ask themselves. what each comes to is worked here
// another way: the measure by taking away, the power by squares, the sum by its two ends, even and odd by the last bit, and the
// steps one after another
static struct { int64_t said[5], off; } asks;
static W asks_stands(void) { const W k = key("asks"); W h = laid(k, 40, (W)asks.off); for (W i = 0; i < 5; i++) h ^= laid(k, 8 * i, (W)asks.said[i]); return h; }
static void says(int64_t a, int64_t b, int64_t way) {
    int64_t g = a, r = b; while (r) { const int64_t left = g % r; g = r; r = left; }
    int64_t power = 1, square = a; const int64_t m = 1000000007;
    for (int64_t e = b; e > 0; e >>= 1) { if (e & 1) power = power * square % m; square = square * square % m; }
    int64_t steps = 0; for (int64_t n = 1; n <= a % 5; n++) steps += 2 * (n + 1) + n;
    asks.said[0] += way * g; asks.said[1] += way * (power % m); asks.said[2] += way * (b * (b + 1) / 2); asks.said[3] += way * (b & 1 ? 2 : 1); asks.said[4] += way * steps;
}
static void asks_holds(int64_t g, int64_t p, int64_t s, int64_t e, int64_t t) { asks.off ^= (asks.said[0] ^ g) | (asks.said[1] ^ p) | (asks.said[2] ^ s) | (asks.said[3] ^ e) | (asks.said[4] ^ t); }
static char *asks_asked(void) {
    memset(&asks, 0, sizeof asks); begin();
    says(1071, 462, 1); step(asks_stands());
    asks_holds(21, 819943791, 106953, 1, 5); step(asks_stands());
    says(1071, 462, -1); step(asks_stands());
    says(3, 20000, 1); step(asks_stands());
    asks_holds(1, 883496652, 200010000, 1, 24); step(asks_stands());
    says(3, 20000, -1); step(asks_stands());
    says(3, 20000, 1); step(asks_stands());
    return say("asked: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// the first line glean says of a program, with a glass on touch or with none
static char *said_of(const char *glean, const char *program, const char *with) {
    Ran r = with ? run(ARGV((char *)glean, "--run", (char *)program, "--touch", (char *)with), (How){.seconds = 600}) : run(ARGV((char *)glean, "--run", (char *)program), (How){.seconds = 600});
    List said = lines(r.out);
    return r.code || !said.n ? say("nothing (%s)", strip(r.err)) : said.v[0];
}
// the programs the draft writes, as it writes them: a journey says the line that stands under it, and a program with no journey is
// checked. a program in several files is written file by file, each under its name, and its journey stands in the last. a program
// that stands on touch says two lines: one with nothing on touch, and under it one with the glass. the laws and worlds the draft
// lists to be refused are not whole programs, and the suite refuses them where they are kept
static void drafted(const char *glean, const char *draft, const char *with) {
    static const char open_[] = "<sourcecode type=\"glean\"", named[] = " name=\"", begins[] = "><![CDATA[\n", line_[] = "<sourcecode type=\"text\"><![CDATA[\n", shut[] = "]]></sourcecode>";
    char *text = slurp(draft, NULL), *tmp = tempdir(".build"), *folder = at_path(tmp, "drafted");
    size_t journeys = 0; int touched = 0;
    for (char *p = strstr(text, open_); p; p = strstr(p + 1, open_)) {
        char *q = p + sizeof open_ - 1, *name = NULL;
        if (starts(q, named)) { q += sizeof named - 1; name = keep(q, strcspn(q, "\"")); q += strlen(name) + 1; }
        if (!starts(q, begins)) die("rules: %s has a program that does not begin", draft);
        char *from = q + sizeof begins - 1, *to = strstr(from, shut);
        if (!to) die("rules: %s has a program that does not end", draft);
        char *program = keep(from, (size_t)(to - from));
        if (strstr(program, "-- rule ")) continue;
        char *file = at_path(tmp, "drafted.glean");
        const int goes = starts(program, "journey ") || strstr(program, "\njourney ");
        if (name) { mkdirs(folder); file = folder; spit_text(at_path(folder, name), program); touched |= !!strstr(program, " on touch"); if (!goes) continue; }
        else { spit_text(file, program); touched = !!strstr(program, " on touch"); }
        if (!goes) {
            Ran r = run(ARGV((char *)glean, file), (How){.seconds = 600});
            if (r.code) die("rules: a program of %s is refused\n%s%s", draft, r.out, r.err);
            continue;
        }
        char *next = to;
        for (int k = 0; k <= touched; k++) {
            next = strstr(next, line_);
            if (!next) die("rules: %s states no line under a journey", draft);
            next += sizeof line_ - 1;
            char *stated = keep(next, strcspn(next, "\n")), *said = said_of(glean, file, k ? with : NULL);
            if (strcmp(said, stated)) die("rules: %s\n  the draft states  %s\n  the machine says %s", draft, stated, said);
        }
        journeys++; touched = 0;
        if (name) rmtree(folder);
    }
    rmtree(tmp);
    if (journeys < 8) die("rules: %s writes %zu journeys, and eight are worked here", draft, journeys);
}

int main(int argc, char **argv) {
    const char *glean = argc > 1 ? argv[1] : ".build/toolchain/bin/glean";
    if (!is_file(glean)) die("rules: build glean first");
    char *tmp = tempdir(".build"), *with = glass_file(tmp);
    drafted(glean, "docs/ietf/draft-lmtlssss-glean-05.xml", with);
    struct { const char *program; char *line; const char *with; } all[] = {
        {"examples/one.glean", figured(), NULL}, {"examples/cursor.glean", crossed(), NULL}, {"examples/heap.glean", heaped(), NULL},
        {"examples/stage.glean", played(0), NULL}, {"examples/stage.glean", played(1), with},
        {"examples/bridge", bridged(0), NULL}, {"examples/bridge", bridged(1), with},
        {"examples/shared.glean", shared(), NULL}, {"examples/far.glean", passed(), NULL}, {"examples/asks.glean", asks_asked(), NULL}};
    const size_t n = sizeof all / sizeof all[0]; size_t journeys = 0;
    for (size_t i = 0; i < n; i++) {
        char *said = said_of(glean, all[i].program, all[i].with);
        if (strcmp(said, all[i].line)) die("rules: %s%s\n  the rules say    %s\n  the machine says %s", all[i].program, all[i].with ? " with the glass" : "", all[i].line, said);
        journeys += !all[i].with;
    }
    rmtree(tmp);
    printf("rules: stage and bridge are worked with nothing on touch and with the glass of the draft, %zu lines in all\n", n);
    printf("rules: %zu journeys worked from the rules alone, each says the line the machine says\n", journeys);
    return 0;
}
