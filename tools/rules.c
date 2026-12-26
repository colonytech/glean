// rules: the line of a journey, worked from the rules alone.
//
// the machine says one line of a journey: how many instructions it did and what it saw. that line is made of where the worlds
// stand after each instruction, and where they stand is a matter of rules that fit on a page: the key of a name, the word a
// place comes to, the root of the nest, and the step of the cursor. the internet-draft of glean states them. this tool uses none
// of the machine. it lays three small worlds by hand, does their laws in plain steps written here, and works the line out
// from those rules. then it asks glean for the line of the same three programs, and the two have to be the same line.
//
// the draft is kept beside the language, under docs/ietf. every whole program it writes is taken out of it as it stands and
// handed to glean, and each journey among them has to say the line the draft states under it.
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

// ---------------------------------------------------------------- the nest: one register, places at any address

enum { PLACES = 256 };
static struct { W at, is; } nest[PLACES]; static size_t places;
static W *nest_place(W at) {
    for (size_t i = 0; i < places; i++) if (nest[i].at == at) return &nest[i].is;
    if (places == PLACES) die("rules: the nest of this tool holds %d places", PLACES);
    nest[places].at = at; nest[places].is = 0;
    return &nest[places++].is;
}
// a block of eight places: nothing where all eight are nothing
static W block(W b) {
    W w[8] = {0}, any = 0;
    for (size_t i = 0; i < places; i++) if (nest[i].at >> 3 == b) { w[nest[i].at & 7] = nest[i].is; any |= nest[i].is; }
    if (!any) return 0;
    W h = UINT64_C(0x243F6A8885A308D3);
    for (int i = 0; i < 8; i++) h = mix(h, w[i]);
    return h | 1;
}
static int holds(W from, unsigned depth) {       // whether any place under a tree holds something
    for (size_t i = 0; i < places; i++) if (nest[i].is && (nest[i].at >> 3) >> depth == from >> depth) return 1;
    return 0;
}
// a tree of blocks: its two halves, or nothing where both are nothing
static W tree(W from, unsigned depth) {
    if (!holds(from, depth)) return 0;
    if (!depth) return block(from);
    const W lo = tree(from, depth - 1), hi = tree(from + (UINT64_C(1) << (depth - 1)), depth - 1);
    return lo || hi ? mix(mix(UINT64_C(0x13198A2E03707344), lo), hi) | 1 : 0;
}
// what a register of the nest brings to the root: nothing where it holds nothing
static W nest_root(const char *name) {
    W far = 0; int any = 0;
    for (size_t i = 0; i < places; i++) if (nest[i].is) { any = 1; if (nest[i].at >> 3 > far) far = nest[i].at >> 3; }
    if (!any) return 0;
    unsigned depth = 0;
    while (depth < 61 && far >> depth) depth++;
    return mix(mix(mix(UINT64_C(0x082EFA98EC4E6C89), key(name)), depth), tree(0, depth)) | 1;
}

// ---------------------------------------------------------------- three journeys, by hand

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
static W heap_stands(void) { const W k = key("heap"); return laid(k, 0, heap.count) ^ laid(k, 8, (W)heap.sum) ^ nest_root("x"); }
static void lay(int64_t value) { *nest_place(heap.count) += (W)value; heap.count++; }
static char *heaped(void) {
    memset(&heap, 0, sizeof heap); places = 0; begin();
    for (int64_t k = 0; k < 100; k++) { lay(k * k - 50); step(heap_stands()); }
    for (W v = 0; v < heap.count; v++) heap.sum += (int64_t)*nest_place(v);
    step(heap_stands());
    *nest_place(UINT64_C(1099511627776)) ^= (heap.count ^ 100) | ((W)heap.sum ^ 323350); step(heap_stands());
    lay(-1); step(heap_stands());
    return say("heaped: %" PRIu64 " instructions, seen %016" PRIx64 ", returned", clock_, seen);
}

// the programs the draft writes, as it writes them: a journey says the line that stands under it, and a program with no journey is
// checked. the laws and worlds it lists to be refused are not whole programs, and the suite refuses them where they are kept
static void drafted(const char *glean, const char *draft) {
    static const char open_[] = "<sourcecode type=\"glean\"><![CDATA[\n", line_[] = "<sourcecode type=\"text\"><![CDATA[\n", shut[] = "]]></sourcecode>";
    char *text = slurp(draft, NULL), *tmp = tempdir(".build");
    size_t journeys = 0;
    for (char *p = strstr(text, open_); p; p = strstr(p + 1, open_)) {
        char *from = p + sizeof open_ - 1, *to = strstr(from, shut);
        if (!to) die("rules: %s has a program that does not end", draft);
        char *program = keep(from, (size_t)(to - from));
        if (strstr(program, "-- rule ")) continue;
        char *file = at_path(tmp, "drafted.glean");
        spit_text(file, program);
        if (!strstr(program, "\njourney ")) {
            Ran r = run(ARGV((char *)glean, file), (How){.seconds = 600});
            if (r.code) die("rules: a program of %s is refused\n%s%s", draft, r.out, r.err);
            continue;
        }
        char *next = strstr(to, line_);
        if (!next) die("rules: %s states no line under a journey", draft);
        next += sizeof line_ - 1;
        char *stated = keep(next, strcspn(next, "\n"));
        Ran r = run(ARGV((char *)glean, "--run", file), (How){.seconds = 600});
        List said = lines(r.out);
        if (r.code || !said.n || strcmp(said.v[0], stated)) die("rules: %s\n  the draft states  %s\n  the machine says %s", draft, stated, said.n ? said.v[0] : r.err);
        journeys++;
    }
    rmtree(tmp);
    if (journeys < 3) die("rules: %s writes %zu journeys, and three are worked here", draft, journeys);
}

int main(int argc, char **argv) {
    const char *glean = argc > 1 ? argv[1] : ".build/toolchain/bin/glean";
    if (!is_file(glean)) die("rules: build glean first");
    drafted(glean, "docs/ietf/draft-lmtlssss-glean-01.xml");
    struct { const char *file; char *line; } all[] = {{"examples/one.glean", figured()}, {"examples/cursor.glean", crossed()}, {"examples/heap.glean", heaped()}};
    const size_t n = sizeof all / sizeof all[0];
    for (size_t i = 0; i < n; i++) {
        Ran r = run(ARGV((char *)glean, "--run", (char *)all[i].file), (How){.seconds = 600});
        if (r.code) die("rules: %s did not come back\n%s%s", all[i].file, r.out, r.err);
        List said = lines(r.out);
        if (!said.n || strcmp(said.v[0], all[i].line)) die("rules: %s\n  the rules say    %s\n  the machine says %s", all[i].file, all[i].line, said.n ? said.v[0] : "nothing");
    }
    printf("rules: %zu journeys worked from the rules alone, each says the line the machine says\n", n);
    return 0;
}
