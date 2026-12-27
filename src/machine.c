// machine.c: the machine inside glean.
//
// a program is handed over as it was checked: its worlds, its laws with the way back the kernel made of each, and its journeys.
// a journey is a line of instructions. an instruction names a law, says which way it is done and gives it up to seven numbers.
// the instructions come in through one pbit bank and one qbit page, fifteen to the page's window, and the law each names is
// done on the worlds, which are laid here as glean lays them, and on the nest. after every instruction the machine's own cursor
// steps: its root is what everything stands at, its clock is how many were done, and what it has seen is every root in its turn.
// then the journey is read from its end and every instruction is undone. the root, the clock, what was seen and the page are
// nothing again, and so is every world.
//
// the machine has ports and no other way across its boundary. a register stands on a port, and where a journey names the port
// the register crosses: light and sound go out whole to what stands for the device, and touch comes in as the device's next
// plane, laid by instructions of the port that pass through the bank and the page like every other. read from its end, the
// journey gives the same light and sound again and lays the plane before.
//
// no law is written here and no way back is made here. a step is done as its printed c does it, number for number: a number is
// thirty-two bits or sixty-four, counted with a sign or without one, and two that meet are made the wider and the unsigned of the
// two. where the c leaves a number unsaid, the machine says it: a count past the width of what is moved goes round the width, and
// a number is never divided by nothing.
#if defined(_WIN32) && defined(__x86_64__) && defined(__clang__)
#define GLEAN_WIN_SYSV
#define GLEAN_EMITTED_ABI __attribute__((sysv_abi))
/* the stock crt jump restores the saved c frame without unwinding generated frames. */
#define __USE_MINGW_SETJMP_NON_SEH
#else
#define GLEAN_EMITTED_ABI
#endif
#if defined(_WIN32)
#define GLEAN_RUNTIME_ONLY
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <unistd.h>
#endif
#include "../tools/tool.h"
#include <inttypes.h>
#include <setjmp.h>
#if !defined(_WIN32) && !defined(GLEAN_FREESTANDING)
#include <pthread.h>
#include <sys/mman.h>
#include <sys/resource.h>
#endif
#if defined(__linux__) && defined(GLEAN_LINUX_SOUND)
#define GLEAN_NATIVE_PCM
#include "linux-pcm.inc"
#endif
#if defined(__linux__) && defined(GLEAN_LINUX_TABLET)
#define GLEAN_NATIVE_TABLET
#include "linux-tablet.inc"
#endif
#define GLEAN_NEST_HERE
#include "glean/nest.h"
#include "qbit/boundary.h"
#include "pbit/pbit_window.h"
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
#include "linux-screen.h"
#include "linux-screen.inc"
static LinuxScreen screen = {.fd = -1};
#endif
#include "glean_machine.inc"                     // what glean printed of src/machine.glean: the words every law may use, and the cursor's own step

enum { I32, U32, I64, U64 };                // what a number is, in the order two of them are made one: the later of the two
enum { ADD, SUB, FLIP, TURN };
enum { FIELDS = 8, BLOCK = 15, SEEN = START + FIELDS * BLOCK, DEEP = 64, ASKS = 1 << 20 };       // rounds stand 64 deep, and a fn asks itself 2^20 deep
_Static_assert(START + FIELDS * BLOCK < 128, "fifteen instructions of eight words fit the window of the page, and what was seen has a word after them");
#define ROUND UINT64_MAX                    // an instruction that is no law: a round opens or closes
#define PORT (UINT64_MAX - 1)               // and another: what a port gives is laid, six words where the first number says
enum { LIGHT = 1, SOUND, TOUCH, PORTS, SPAN = 48, GLASS = 256 };     // a plane of touch is softpoint's glass: sixteen points of four words

typedef struct World World;
typedef struct Reg Reg;
typedef struct Fn Fn;
typedef struct Node Node;
typedef struct Step Step;
typedef uint64_t (*Val)(const Node *, uint64_t *);
typedef void (*Do)(const Step *, uint64_t *);

struct Reg {
    const char *name; World *world;
    int bytes, sign, t;                     // how it is kept, and what it is when it is read
    int64_t lo; unsigned __int128 m; int whole, masked; uint64_t mask, ones;
    int dims; uint64_t dim[8]; size_t off;
    int own, lent, nest, port; uint64_t key;
    int clocked; int64_t before; const J *clock; const J *index;
};
struct Fn { const char *name; World *world; const J *args, *text; const Node *body; int n, made, itself, slots, wanted; size_t at, bytes; };      // itself: the fn asks itself, directly or through others
struct World { const char *name; uint64_t key; int closed, nested; Reg *reg; size_t regs; Fn *fn; size_t fns; unsigned char *mem; size_t bytes, room; uint64_t stand; };
struct Node { Val f; int t; const Node *a, *b, *c; uint64_t k; const Reg *r; const Node **ix; int n, slot, wire, wires; int *into; Fn *fn; void *call; };
struct Step { Do f; const Step **s; int n; const Node *a, *b, *c; const Reg *r, *q; const Node **ix, **jx; int slot, act, up, out, strung, wire, wires, wire2, wires2, tz; int64_t z; };
typedef void (GLEAN_EMITTED_ABI *Code)(uint64_t *);
typedef struct { const char *name; World *world; int given; const char **param; const Step *step, *back; uint64_t *env; int slots; Code code, code_back; size_t at, at_back, bytes, bytes_back; } Law;
typedef struct Jo Jo;
struct Jo { int kind; size_t law; int back, n, slot; const Node **num; const Node *count; Jo *body; size_t len; };
typedef struct { const char *name; Jo *step; size_t len; int slots; } Journey;

static const char *const PORT_NAME[PORTS] = {"", "light", "sound", "touch"};
// what stands on each port, what stands for its device, and what crossed
static struct { Reg *reg; size_t size; const char *path; FILE *f; uint64_t planes, crossed, times, bytes, given; } Pt[PORTS];
static World *worlds; static size_t nworlds;
static Law *laws; static size_t nlaws;
static Journey *journeys; static size_t njourneys;
static struct {
    glean_nest *nest; char token; glean_machine cursor; qr_page page;
    int back, lost, depth, held; uint64_t was[DEEP], window[FIELDS * BLOCK];
    uint64_t count, words, asked, wrong;
    jmp_buf out; char why[512]; const char *law;
    int coded; uintptr_t floor;                  // the laws are done as the machine's own code, and how far down the stack may go
    uint64_t open;                               // how many askings of fns that ask themselves are open
} M;

// ---------------------------------------------------------------- what stops the machine

static _Noreturn void stop(const char *f, ...) {
    va_list a; va_start(a, f); vsnprintf(M.why, sizeof M.why, f, a); va_end(a);
    longjmp(M.out, 1);
}
static void ask(int so) { M.asked++; M.wrong += !so; }

// ---------------------------------------------------------------- what everything stands at

static inline uint64_t fold(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }
static inline uint64_t term(uint64_t key, uint64_t at, uint64_t is) { return is ? fold(fold(key, at), is) : 0; }
// a world's places, each folded with where it is laid. nothing anywhere is 0
static uint64_t stand_of(const World *w) {
    uint64_t h = 0;
    for (size_t k = 0; k < w->regs; k++) {
        const Reg *r = &w->reg[k]; size_t cells = r->own ? 1 : 0;
        for (int d = 0; d < r->dims; d++) cells *= (size_t)r->dim[d];
        for (size_t i = 0; i < cells; i++) { uint64_t v = 0; const size_t at = r->off + i * (size_t)r->bytes; memcpy(&v, w->mem + at, (size_t)r->bytes); h ^= term(w->key, at, v); }
    }
    return h;
}
// the same, kept as the laws change it: the nest's root and what every world came to
static uint64_t standing(void) {
    uint64_t h = M.nest ? glean_nest_settle(M.nest) : 0;
    for (size_t k = 0; k < nworlds; k++) h ^= worlds[k].stand;
    return h;
}

// ---------------------------------------------------------------- registers

static inline uint64_t fit(const Reg *r, uint64_t v) {
    switch (r->bytes << 1 | r->sign) {
    case 2: return (uint8_t)v; case 3: return (uint64_t)(int64_t)(int8_t)v;
    case 4: return (uint16_t)v; case 5: return (uint64_t)(int64_t)(int16_t)v;
    case 8: return (uint32_t)v; case 9: return (uint64_t)(int64_t)(int32_t)v;
    default: return v;
    }
}
static inline uint64_t load(const Reg *r, const unsigned char *p) { uint64_t v = 0; memcpy(&v, p, (size_t)r->bytes); return fit(r, v); }
static inline void store(const Reg *r, unsigned char *p, uint64_t v) {
    World *w = r->world; uint64_t old = 0;
    memcpy(&old, p, (size_t)r->bytes); v &= r->ones;
    if (old == v) return;
    memcpy(p, &v, (size_t)r->bytes);
    const uint64_t here = fold(w->key, (uint64_t)(p - w->mem));
    w->stand ^= (old ? fold(here, old) : 0) ^ (v ? fold(here, v) : 0);
}
static _Noreturn void past(const Reg *r, uint64_t i, uint64_t n) { stop("%s: %s[%" PRId64 "] is past the %" PRIu64 " that are %s", M.law, r->name, (int64_t)i, n, r->lent ? "borrowed" : "laid"); }
// a place: bytes that are laid, or a word of the nest or of a wire
typedef struct { const Reg *r; unsigned char *p; uint64_t *w; } Place;
static inline Place place(const Reg *r, const Node *const *ix, int wire, int wires, uint64_t *e) {
    Place at = {r, NULL, NULL};
    if (r->lent) { const uint64_t i = ix[0]->f(ix[0], e); if (i >= (uint64_t)wires) past(r, i, (uint64_t)wires); at.w = e + wire + i; }
    else if (r->nest) at.w = glean_nest_put(&M.token, r->key, ix[0]->f(ix[0], e));
    else {
        uint64_t k = 0;
        for (int d = 0; d < r->dims; d++) { const uint64_t i = ix[d]->f(ix[d], e); if (i >= r->dim[d]) past(r, i, r->dim[d]); k = k * r->dim[d] + i; }
        at.p = r->world->mem + r->off + k * (size_t)r->bytes;
    }
    return at;
}
static inline uint64_t get(Place at) { return at.p ? load(at.r, at.p) : fit(at.r, *at.w); }
static inline void set(Place at, uint64_t v) { if (at.p) store(at.r, at.p, v); else *at.w = fit(at.r, v); }

// ---------------------------------------------------------------- what a number is worth

static inline uint64_t conv(int t, uint64_t v) { return t == I32 ? (uint64_t)(int64_t)(int32_t)v : t == U32 ? (uint32_t)v : v; }
static inline int same(int ta, uint64_t a, int tb, uint64_t b) { const int t = ta > tb ? ta : tb; return conv(t, a) == conv(t, b); }
#define E(name) static uint64_t name(const Node *n, uint64_t *e)
#define A (n->a->f(n->a, e))
#define B (n->b->f(n->b, e))
#define I(x) ((uint64_t)(int64_t)(int32_t)(x))
#define U(x) ((uint64_t)(uint32_t)(x))
// what two numbers make. each is said four ways, so that a number written down or a name is read where it stands and not asked for
#define TWO(X) \
    X(add_w, a + b) X(add_i, I(a + b)) X(add_u, U(a + b)) X(sub_w, a - b) X(sub_i, I(a - b)) X(sub_u, U(a - b)) X(mul_w, a * b) X(mul_i, I(a * b)) X(mul_u, U(a * b)) \
    X(band, a & b) X(bxor, a ^ b) X(bor, a | b) \
    X(shl_i, I((uint32_t)a << (b & 31))) X(shl_u, U((uint32_t)a << (b & 31))) X(shl_w, a << (b & 63)) \
    X(shr_i, I((int32_t)a >> (b & 31))) X(shr_u, U((uint32_t)a >> (b & 31))) X(shr_l, (uint64_t)((int64_t)a >> (b & 63))) X(shr_w, a >> (b & 63)) \
    X(lt_s, (int64_t)a < (int64_t)b) X(lt_u, a < b) X(le_s, (int64_t)a <= (int64_t)b) X(le_u, a <= b) \
    X(gt_s, (int64_t)a > (int64_t)b) X(gt_u, a > b) X(ge_s, (int64_t)a >= (int64_t)b) X(ge_u, a >= b) X(eq, a == b) X(ne, a != b)
#define X(name, expr) \
    E(v_##name) { const uint64_t a = A, b = B; return (uint64_t)(expr); } \
    E(v_##name##_k) { const uint64_t a = A, b = n->k; return (uint64_t)(expr); } \
    E(v_##name##_v) { const uint64_t a = e[n->slot], b = B; return (uint64_t)(expr); } \
    E(v_##name##_vk) { const uint64_t a = e[n->slot], b = n->k; return (uint64_t)(expr); }
TWO(X)
#undef X
static const struct { Val f, k, v, vk; } QUICK[] = {
#define X(name, expr) {v_##name, v_##name##_k, v_##name##_v, v_##name##_vk},
    TWO(X)
#undef X
};
E(v_num) { (void)e; return n->k; }
E(v_var) { return e[n->slot]; }
E(v_i32) { return I(A); }
E(v_u32) { return U(A); }
static _Noreturn void nothing(void) { stop("%s: a number is divided by nothing", M.law); }
// a number over another, each kind its own way. the walked step and the machine's own code both ask these
static uint64_t GLEAN_EMITTED_ABI q_div_i(uint64_t x, uint64_t y) { const int32_t a = (int32_t)x, b = (int32_t)y; if (!b) nothing(); return (uint64_t)(int64_t)(b == -1 ? (int32_t)(0u - (uint32_t)a) : a / b); }
static uint64_t GLEAN_EMITTED_ABI q_div_u(uint64_t x, uint64_t y) { const uint32_t a = (uint32_t)x, b = (uint32_t)y; if (!b) nothing(); return a / b; }
static uint64_t GLEAN_EMITTED_ABI q_div_l(uint64_t x, uint64_t y) { const int64_t a = (int64_t)x, b = (int64_t)y; if (!b) nothing(); return b == -1 ? 0 - (uint64_t)a : (uint64_t)(a / b); }
static uint64_t GLEAN_EMITTED_ABI q_div_w(uint64_t a, uint64_t b) { if (!b) nothing(); return a / b; }
static uint64_t GLEAN_EMITTED_ABI q_mod_i(uint64_t x, uint64_t y) { const int32_t a = (int32_t)x, b = (int32_t)y; if (!b) nothing(); return (uint64_t)(int64_t)(b == -1 ? 0 : a % b); }
static uint64_t GLEAN_EMITTED_ABI q_mod_u(uint64_t x, uint64_t y) { const uint32_t a = (uint32_t)x, b = (uint32_t)y; if (!b) nothing(); return a % b; }
static uint64_t GLEAN_EMITTED_ABI q_mod_l(uint64_t x, uint64_t y) { const int64_t a = (int64_t)x, b = (int64_t)y; if (!b) nothing(); return b == -1 ? 0 : (uint64_t)(a % b); }
static uint64_t GLEAN_EMITTED_ABI q_mod_w(uint64_t a, uint64_t b) { if (!b) nothing(); return a % b; }
#define OVER(name) E(v_##name) { const uint64_t a = A, b = B; return q_##name(a, b); }
OVER(div_i) OVER(div_u) OVER(div_l) OVER(div_w) OVER(mod_i) OVER(mod_u) OVER(mod_l) OVER(mod_w)
#undef OVER
E(v_and) { return A && B; } E(v_or) { return A || B; } E(v_not) { return !A; }
E(v_neg_w) { return 0 - A; } E(v_neg_i) { return I(0 - A); } E(v_neg_u) { return U(0 - A); }
E(v_inv_w) { return ~A; } E(v_inv_u) { return (uint32_t)~A; }
E(v_if) { return A ? B : n->c->f(n->c, e); }
static _Noreturn void deep(void) { stop("%s: a fn asks itself %d deep and no deeper", M.law, ASKS); }
static _Noreturn void roomless(void) { stop("%s: the stack this system gives the machine has no room for a fn asked this deep", M.law); }
E(v_call) {                                     // a fn that asks itself: a frame of its own, what it is given worked out first, and then one asking deeper
    const Fn *f = n->fn; uint64_t frame[f->slots > 0 ? f->slots : 1];
    if ((uintptr_t)(void *)frame < M.floor) roomless();
    for (int i = 0; i < n->n; i++) frame[i] = n->ix[i]->f(n->ix[i], e);
    if (M.open == ASKS) deep();
    M.open++;
    const uint64_t v = f->body->f(f->body, frame);
    M.open--;
    return v;
}
E(v_given) { for (int i = 0; i < n->n; i++) e[n->into[i]] = n->ix[i]->f(n->ix[i], e); return A; }      // a fn said where it is asked: what it is given is worked out once
E(v_word1) { return (uint64_t)((int64_t (*)(int64_t))n->call)((int64_t)A); }
E(v_word2) { const int64_t a = (int64_t)A; return (uint64_t)((int64_t (*)(int64_t, int64_t))n->call)(a, (int64_t)B); }
E(v_word3) { const int64_t a = (int64_t)A, b = (int64_t)B; return (uint64_t)((int64_t (*)(int64_t, int64_t, int64_t))n->call)(a, b, (int64_t)n->c->f(n->c, e)); }
E(v_laid1) {
    const Reg *r = n->r; const uint64_t i = n->ix[0]->f(n->ix[0], e);
    if (i >= r->dim[0]) past(r, i, r->dim[0]);
    return load(r, r->world->mem + r->off + i * (size_t)r->bytes);
}
E(v_laid) {
    const Reg *r = n->r; uint64_t k = 0;
    for (int d = 0; d < r->dims; d++) { const uint64_t i = n->ix[d]->f(n->ix[d], e); if (i >= r->dim[d]) past(r, i, r->dim[d]); k = k * r->dim[d] + i; }
    return load(r, r->world->mem + r->off + k * (size_t)r->bytes);
}
E(v_nest) { return fit(n->r, glean_nest_get(&M.token, n->r->key, n->ix[0]->f(n->ix[0], e))); }
E(v_wire) { const uint64_t i = n->ix[0]->f(n->ix[0], e); if (i >= (uint64_t)n->wires) past(n->r, i, (uint64_t)n->wires); return fit(n->r, e[n->wire + i]); }

#define GLEAN_PRIMITIVE_WORDS(X) \
    X(2, mulq) X(2, divq) X(1, sqrtq) X(1, log2q) X(2, hypq) X(2, rootq) \
    X(2, addf) X(2, subf) X(2, mulf) X(2, divf) X(2, remf) X(2, cmpf) \
    X(3, fmaf) X(2, addd) X(2, subd) X(2, muld) X(2, divd) X(2, remd) \
    X(2, cmpd) X(3, fmad) X(1, sqrtd) X(1, ftod) X(1, dtof) X(1, itof) \
    X(1, ltof) X(1, itod) X(1, ltod) X(1, ftoi) X(1, ftol) X(1, dtoi) \
    X(1, dtol) X(2, addl) X(2, subl) X(2, mull) X(2, shll) X(2, shrl)

#if defined(GLEAN_WIN_SYSV)
#define GLEAN_BRIDGE_1(word) static int64_t GLEAN_EMITTED_ABI bridge_##word(int64_t a) { return glean_##word(a); }
#define GLEAN_BRIDGE_2(word) static int64_t GLEAN_EMITTED_ABI bridge_##word(int64_t a, int64_t b) { return glean_##word(a, b); }
#define GLEAN_BRIDGE_3(word) static int64_t GLEAN_EMITTED_ABI bridge_##word(int64_t a, int64_t b, int64_t c) { return glean_##word(a, b, c); }
#define GLEAN_BRIDGE(arity, word) GLEAN_BRIDGE_##arity(word)
GLEAN_PRIMITIVE_WORDS(GLEAN_BRIDGE)
#undef GLEAN_BRIDGE
#undef GLEAN_BRIDGE_1
#undef GLEAN_BRIDGE_2
#undef GLEAN_BRIDGE_3
#define GLEAN_CODE_WORD(word) bridge_##word
#else
#define GLEAN_CODE_WORD(word) glean_##word
#endif
#define GLEAN_WORD(arity, word) {#word, arity, (void *)glean_##word, (void *)GLEAN_CODE_WORD(word)},
static const struct { const char *name; int given; void *f, *coded; } WORDS[] = {
    GLEAN_PRIMITIVE_WORDS(GLEAN_WORD)
};
#undef GLEAN_WORD
#undef GLEAN_CODE_WORD
#undef GLEAN_PRIMITIVE_WORDS

// ---------------------------------------------------------------- a law, made ready

typedef struct { const char *name; int slot, t; const Node *is; } Name;
typedef struct { const Reg *r; int wire, wires; } Lent;
typedef struct { World *world; const char *law; Name name[256]; int names, floor; Lent lent[32]; int lents; int slots, top; } Ctx;
static _Noreturn void refuse(const Ctx *c, const char *f, ...) {
    char why[400]; va_list a; va_start(a, f); vsnprintf(why, sizeof why, f, a); va_end(a);
    die("%s: %s", c->law, why); exit(1);
}
static Node *node(Val f, int t) { Node *n = need(sizeof *n); n->f = f; n->t = t; return n; }
static const Node *num(int t, uint64_t k) { Node *n = node(v_num, t); n->k = k; return n; }
static int counted(const Node *n) { return n->f == v_num; }
static const Node *settled(Node *n) {       // what is made of numbers alone is a number
    if ((n->a && !counted(n->a)) || (n->b && !counted(n->b)) || (n->c && !counted(n->c))) return n;
    n->k = n->f(n, NULL); n->f = v_num; n->a = n->b = n->c = NULL;
    return n;
}
static const Node *quick(Node *n) {         // a number written down or a name is read where it stands
    if (n->a && n->b && counted(n->a) && counted(n->b)) return settled(n);
    const int k = n->b && counted(n->b), v = n->a && n->a->f == v_var;
    for (size_t i = 0; i < sizeof QUICK / sizeof *QUICK; i++) if (QUICK[i].f == n->f) {
        if (k) n->k = n->b->k;
        if (v) n->slot = n->a->slot;
        n->f = k && v ? QUICK[i].vk : k ? QUICK[i].k : v ? QUICK[i].v : n->f;
        break;
    }
    return n;
}
static const Node *to(int t, const Node *a) {
    if (a->t == t) return a;
    if (t >= I64) { Node *n = need(sizeof *n); *n = *a; n->t = t; return n; }
    Node *n = node(t == I32 ? v_i32 : v_u32, t); n->a = a;
    return settled(n);
}
static const Node *two(const Ctx *c, const char *op, const Node *a, const Node *b) {
    const int shift = !strcmp(op, "<<") || !strcmp(op, ">>"), t = shift ? a->t : a->t > b->t ? a->t : b->t;
    Node *n = node(NULL, t);
    if (!strcmp(op, "&&") || !strcmp(op, "||")) { n->f = op[0] == '&' ? v_and : v_or; n->t = I32; n->a = a; n->b = b; return settled(n); }
    n->a = shift ? a : to(t, a); n->b = shift ? b : to(t, b);
    if (!strcmp(op, "+")) n->f = t == I32 ? v_add_i : t == U32 ? v_add_u : v_add_w;
    else if (!strcmp(op, "-")) n->f = t == I32 ? v_sub_i : t == U32 ? v_sub_u : v_sub_w;
    else if (!strcmp(op, "*")) n->f = t == I32 ? v_mul_i : t == U32 ? v_mul_u : v_mul_w;
    else if (!strcmp(op, "/")) { n->f = t == I32 ? v_div_i : t == U32 ? v_div_u : t == I64 ? v_div_l : v_div_w; return n; }
    else if (!strcmp(op, "%")) { n->f = t == I32 ? v_mod_i : t == U32 ? v_mod_u : t == I64 ? v_mod_l : v_mod_w; return n; }
    else if (!strcmp(op, "<<")) n->f = t == I32 ? v_shl_i : t == U32 ? v_shl_u : v_shl_w;
    else if (!strcmp(op, ">>")) n->f = t == I32 ? v_shr_i : t == U32 ? v_shr_u : t == I64 ? v_shr_l : v_shr_w;
    else if (!strcmp(op, "&")) n->f = v_band; else if (!strcmp(op, "^")) n->f = v_bxor; else if (!strcmp(op, "|")) n->f = v_bor;
    else {
        const int sign = t == I32 || t == I64; n->t = I32;
        if (!strcmp(op, "<")) n->f = sign ? v_lt_s : v_lt_u; else if (!strcmp(op, "<=")) n->f = sign ? v_le_s : v_le_u;
        else if (!strcmp(op, ">")) n->f = sign ? v_gt_s : v_gt_u; else if (!strcmp(op, ">=")) n->f = sign ? v_ge_s : v_ge_u;
        else if (!strcmp(op, "==")) n->f = v_eq; else if (!strcmp(op, "!=")) n->f = v_ne;
        else refuse(c, "%s is not a word of glean", op);
    }
    return quick(n);
}
static int slot(Ctx *c, int n) { const int at = c->slots; c->slots += n; if (c->slots > c->top) c->top = c->slots; return at; }
static Reg *reg_of(const Ctx *c, const char *name) {
    for (size_t i = 0; c->world && i < c->world->regs; i++) if (!strcmp(c->world->reg[i].name, name)) return &c->world->reg[i];
    refuse(c, "%s is not a register that is written here", name);
}
// a sign of the language, with as many numbers as it takes: it is no fn, whatever is written under fns
static int sign(const char *f, size_t given) {
    static const char *ops[] = {"*", "/", "%", "+", "-", "<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||", NULL};
    if ((given == 1 && (!strcmp(f, "-") || !strcmp(f, "!") || !strcmp(f, "~"))) || (given == 3 && !strcmp(f, "?"))) return 1;
    for (const char **o = ops; *o; o++) if (!strcmp(*o, f) && given == 2) return 1;
    return 0;
}
static const Node *ex(Ctx *c, const J *j);
static const Node **exs(Ctx *c, const J *l) {
    const Node **v = need(sizeof *v * (l->len + 1));
    for (size_t i = 0; i < l->len; i++) v[i] = ex(c, l->v[i]);
    return v;
}
static const Node *fn_body(Fn *f) {
    if (!f->made) {
        f->made = 1;
        Ctx c = {.world = f->world, .law = f->name};
        if (f->args->len > 16) refuse(&c, "a fn takes sixteen numbers and no more");
        for (size_t i = 0; i < f->args->len; i++) c.name[c.names++] = (Name){f->args->v[i]->s, slot(&c, 1), I64, NULL};      // each has a slot of its own: a fn asked inside lays what it is given above them
        f->n = (int)f->args->len;
        f->body = to(I64, ex(&c, f->text));
        f->slots = c.top;
    }
    return f->body;
}
// a number written down: thirty-two bits where it fits them, as the c has it
static const Node *written(const Ctx *c, const char *text) {
    errno = 0; char *end; const long long v = strtoll(text, &end, 10);
    if (errno || *end) { errno = 0; const unsigned long long u = strtoull(text, &end, 10); if (errno || *end || *text == '-') refuse(c, "%s is past what a number holds", text); return num(U64, u); }
    return num(v > INT32_MIN && v <= INT32_MAX ? I32 : I64, (uint64_t)v);
}
static const Node *ex(Ctx *c, const J *j) {
    const char *kind = j->v[0]->s;
    if (kind[0] == 'n') return written(c, j->v[1]->s);
    if (kind[0] == 'v') {
        for (int i = c->names; i-- > c->floor;) if (!strcmp(c->name[i].name, j->v[1]->s)) {
            if (c->name[i].is) return c->name[i].is;
            Node *n = node(v_var, c->name[i].t); n->slot = c->name[i].slot; return n;
        }
        refuse(c, "%s is not named here", j->v[1]->s);
    }
    if (kind[0] == 'a') {
        Reg *r = reg_of(c, j->v[1]->s); const J *ix = j->v[2];
        Node *n = node(NULL, r->t); n->r = r; n->ix = exs(c, ix); n->n = (int)ix->len;
        if (r->lent) {
            int k = c->lents; while (k-- > 0 && c->lent[k].r != r) {}
            if (k < 0 || ix->len != 1) refuse(c, "%s is lent, and here it is used without being borrowed", r->name);
            n->f = v_wire; n->wire = c->lent[k].wire; n->wires = c->lent[k].wires;
        } else if (r->nest) { if (ix->len != 1) refuse(c, "%s is of the nest and has one address", r->name); n->f = v_nest; }
        else { if ((int)ix->len != r->dims) refuse(c, "%s has %d places and is given %zu", r->name, r->dims, ix->len); n->f = r->dims == 1 ? v_laid1 : v_laid; }
        return n;
    }
    const char *f = j->v[1]->s; const J *l = j->v[2];
    const int word = sign(f, l->len);
    Fn *fn = NULL;
    for (size_t i = 0; !word && c->world && i < c->world->fns; i++) if (!strcmp(c->world->fn[i].name, f)) fn = &c->world->fn[i];
    if (fn && !fn->itself) {                // a fn is said where it is asked. what it is given is worked out once, and a name or a number is read where it stands
        if (fn->args->len != l->len) refuse(c, "%s takes %zu numbers and is given %zu", f, fn->args->len, l->len);
        if (c->names + (int)l->len > 250) refuse(c, "too many names are in use at once");
        const int names = c->names, floor = c->floor, slots = c->slots, first = slot(c, (int)l->len);
        Node *n = node(v_given, I64); n->ix = need(sizeof *n->ix * (l->len + 1)); n->into = need(sizeof *n->into * (l->len + 1));
        Name given[16]; if (l->len > 16) refuse(c, "a fn takes sixteen numbers and no more");
        for (size_t i = 0; i < l->len; i++) {
            const Node *arg = to(I64, ex(c, l->v[i]));
            if (arg->f == v_var || arg->f == v_num) given[i] = (Name){fn->args->v[i]->s, 0, I64, arg};
            else { given[i] = (Name){fn->args->v[i]->s, first + (int)i, I64, NULL}; n->ix[n->n] = arg; n->into[n->n++] = first + (int)i; }
        }
        c->floor = c->names; for (size_t i = 0; i < l->len; i++) c->name[c->names++] = given[i];
        n->a = to(I64, ex(c, fn->text));
        c->names = names; c->floor = floor; c->slots = slots;
        return n->n ? n : n->a;
    }
    const Node **v = exs(c, l);
    if (l->len == 1 && (!strcmp(f, "-") || !strcmp(f, "!") || !strcmp(f, "~"))) {
        Node *n = node(NULL, v[0]->t); n->a = v[0];
        if (f[0] == '!') { n->f = v_not; n->t = I32; }
        else if (f[0] == '-') n->f = n->t == I32 ? v_neg_i : n->t == U32 ? v_neg_u : v_neg_w;
        else n->f = n->t == U32 ? v_inv_u : v_inv_w;
        return settled(n);
    }
    if (l->len == 3 && !strcmp(f, "?")) {
        const int t = v[1]->t > v[2]->t ? v[1]->t : v[2]->t;
        Node *n = node(v_if, t); n->a = v[0]; n->b = to(t, v[1]); n->c = to(t, v[2]);
        return counted(v[0]) ? (v[0]->k ? n->b : n->c) : n;
    }
    if (word) return two(c, f, v[0], v[1]);
    if (!fn) for (size_t i = 0; i < sizeof WORDS / sizeof *WORDS; i++) if (!strcmp(WORDS[i].name, f) && (size_t)WORDS[i].given == l->len) {
        Node *n = node(l->len == 1 ? v_word1 : l->len == 2 ? v_word2 : v_word3, I64); n->call = WORDS[i].f;
        n->a = to(I64, v[0]); if (l->len > 1) n->b = to(I64, v[1]); if (l->len > 2) n->c = to(I64, v[2]);
        return n;
    }
    if (!fn) refuse(c, "%s is not written in glean. say it under fns", f);
    if (fn->args->len != l->len) refuse(c, "%s takes %zu numbers and is given %zu", f, fn->args->len, l->len);
    fn_body(fn);                            // a fn that asks itself is asked as a call, with a frame of its own
    Node *n = node(v_call, I64); n->fn = fn; n->n = (int)l->len; n->ix = v;
    for (size_t i = 0; i < l->len; i++) v[i] = to(I64, v[i]);
    return n;
}

// ---------------------------------------------------------------- a step, done

static void s_seq(const Step *s, uint64_t *e) { for (int i = 0; i < s->n; i++) s->s[i]->f(s->s[i], e); }
static void act_at(const Step *s, Place at, uint64_t x) {
    const Reg *r = s->r; const uint64_t old = get(at);
    const uint64_t v = s->act == ADD ? old + x : s->act == SUB ? old - x : s->act == FLIP ? old ^ x : 0 - old;
    if (r->whole) { set(at, v); return; }
    if (r->masked) { set(at, v & r->mask); return; }
    const int32_t lo = (int32_t)r->lo, m = (int32_t)(uint64_t)r->m;
    if (!m) stop("%s: %s goes round in more numbers than its steps are counted in", M.law, r->name);
    if (s->act == TURN) { set(at, (uint64_t)(int64_t)glean_round(0, (int32_t)(0 - old), lo, m)); return; }
    if (s->act == FLIP) { set(at, (uint64_t)(r->lo + (int64_t)((uint64_t)((int64_t)old - r->lo) ^ (uint64_t)glean_rest((int64_t)x, (int64_t)(uint64_t)r->m)))); return; }
    ask((int64_t)x == (int64_t)(int32_t)x);
    set(at, (uint64_t)(int64_t)glean_round((int32_t)old, (int32_t)(s->act == SUB ? 0 - x : x), lo, m));
}
static void s_act(const Step *s, uint64_t *e) {
    const Place at = place(s->r, s->ix, s->wire, s->wires, e);
    act_at(s, at, s->act == TURN ? 0 : s->a->f(s->a, e));
}
static void s_act1(const Step *s, uint64_t *e) {
    const Reg *r = s->r; const uint64_t i = s->ix[0]->f(s->ix[0], e);
    if (i >= r->dim[0]) past(r, i, r->dim[0]);
    unsigned char *p = r->world->mem + r->off + i * (size_t)r->bytes;
    const uint64_t old = load(r, p), x = s->act == TURN ? 0 : s->a->f(s->a, e);
    store(r, p, s->act == ADD ? old + x : s->act == SUB ? old - x : s->act == FLIP ? old ^ x : 0 - old);
}
static void swap_at(Place a, Place b) { const uint64_t x = get(a), y = get(b); set(a, y); set(b, x); }
static void s_swap(const Step *s, uint64_t *e) {
    const Place a = place(s->r, s->ix, s->wire, s->wires, e), b = place(s->q, s->jx, s->wire2, s->wires2, e);
    swap_at(a, b);
}
static void trade_at(const Step *s, Place pa, Place pb, int64_t m, int64_t n) {
    const int64_t a = (int64_t)get(pa), b = (int64_t)get(pb); int64_t p, q;
    ask(m > 0 && n > 0);
    if (!m || !n) stop("%s: %s and %s trade by nothing", M.law, s->r->name, s->q->name);
    const int64_t r = m == -1 ? 0 : glean_rest(a, m), t = n == -1 ? 0 : glean_rest(b, n);
    const int64_t x = (int64_t)((uint64_t)a - (uint64_t)r), y = (int64_t)((uint64_t)b - (uint64_t)t);
    const int64_t u = m == -1 ? (int64_t)(0 - (uint64_t)x) : x / m, w = n == -1 ? (int64_t)(0 - (uint64_t)y) : y / n;
    ask(!__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, t, &p) && same(s->r->t, fit(s->r, (uint64_t)p), I64, (uint64_t)p));
    ask(!__builtin_mul_overflow(w, m, &q) && !__builtin_add_overflow(q, r, &q) && same(s->q->t, fit(s->q, (uint64_t)q), I64, (uint64_t)q));
    set(pa, (uint64_t)u * (uint64_t)n + (uint64_t)t); set(pb, (uint64_t)w * (uint64_t)m + (uint64_t)r);
}
static void s_trade(const Step *s, uint64_t *e) {
    const int64_t m = (int64_t)s->a->f(s->a, e), n = (int64_t)s->b->f(s->b, e);
    const Place pa = place(s->r, s->ix, s->wire, s->wires, e), pb = place(s->q, s->jx, s->wire2, s->wires2, e);
    trade_at(s, pa, pb, m, n);
}
static void s_when(const Step *s, uint64_t *e) { if (s->a->f(s->a, e)) s->s[0]->f(s->s[0], e); }
static void s_let(const Step *s, uint64_t *e) { e[s->slot] = s->a->f(s->a, e); s->s[0]->f(s->s[0], e); }
static void s_each(const Step *s, uint64_t *e) {     // as far as the bound goes. a bound that has a sign and is below nothing counts nothing
    const uint64_t n = conv(s->a->t, s->a->f(s->a, e));
    if (s->a->t == U64 && n >> 63) stop("%s: each counts as far as 2^63 - 1 and no further", M.law);
    const int64_t end = (int64_t)n;
    if (s->up) for (int64_t x = 0; x < end; x++) { e[s->slot] = (uint64_t)x; s->s[0]->f(s->s[0], e); }
    else for (int64_t x = end; x-- > 0;) { e[s->slot] = (uint64_t)x; s->s[0]->f(s->s[0], e); }
}
// a stamp: struck the first time its reason holds, by the moment its clock says. on the way back the strike is undone where there was one
// on the way out: the moment is one the stamp can hold and does not hold yet, and it says whether the stamp stands as it did before
static int once_out(const Step *s, Place at, uint64_t now) {
    const Reg *r = s->r; const uint64_t is = get(at);
    ask((int64_t)now != s->z && same(r->t, fit(r, now), I64, now) && !same(r->t, is, I64, now));
    return same(r->t, is, s->tz, (uint64_t)s->z);
}
// on the way back: 1 where it was struck at this moment, 2 where it stands as before and its reason is still to be asked, 0 where neither
static int once_back(const Step *s, Place at, uint64_t now) {
    const Reg *r = s->r; const uint64_t is = get(at);
    if (is == fit(r, now)) return 1;
    if (same(r->t, is, s->tz, (uint64_t)s->z)) return 2;
    ask(1); return 0;
}
static void s_once(const Step *s, uint64_t *e) {
    const Reg *r = s->r; Place at = place(r, s->ix, s->wire, s->wires, e);
    const uint64_t now = s->b->f(s->b, e);
    if (s->out) {
        if (once_out(s, at, now) && s->a->f(s->a, e)) { set(at, now); s->s[0]->f(s->s[0], e); }
        return;
    }
    const int was = once_back(s, at, now);
    if (was == 1) {
        s->s[0]->f(s->s[0], e);
        at = place(r, s->ix, s->wire, s->wires, e); set(at, (uint64_t)s->z);
        ask(s->a->f(s->a, e) != 0);
    } else if (was == 2) ask(!s->a->f(s->a, e));
}
static void s_lend(const Step *s, uint64_t *e) {
    memset(e + s->wire, 0, sizeof *e * (size_t)s->wires);
    s->s[0]->f(s->s[0], e);
    if (!s->strung) for (int i = 0; i < s->wires; i++) ask(e[s->wire + i] == 0);
}
static void s_skip(const Step *s, uint64_t *e) { (void)s; (void)e; }

static void wires(const Ctx *c, const Reg *r, int *wire, int *n) {
    *wire = *n = 0;
    if (!r->lent) return;
    int k = c->lents; while (k-- > 0 && c->lent[k].r != r) {}
    if (k < 0) refuse(c, "%s is lent, and here it is used without being borrowed", r->name);
    *wire = c->lent[k].wire; *n = c->lent[k].wires;
}
static const Step *st(Ctx *c, const J *j) {
    const char *kind = j->v[0]->s; Step *s = need(sizeof *s);
    if (!strcmp(kind, "skip")) { s->f = s_skip; return s; }
    if (!strcmp(kind, "seq")) {
        s->f = s_seq; s->n = (int)j->len - 1; s->s = need(sizeof *s->s * j->len);
        for (int i = 0; i < s->n; i++) s->s[i] = st(c, j->v[i + 1]);
        return s->n == 1 ? s->s[0] : s;
    }
    if (!strcmp(kind, "act")) {
        const char *o = j->v[1]->s;
        s->f = s_act; s->act = !strcmp(o, "add") ? ADD : !strcmp(o, "sub") ? SUB : !strcmp(o, "flip") ? FLIP : TURN;
        s->r = reg_of(c, j->v[2]->s); s->ix = exs(c, j->v[3]); s->a = ex(c, j->v[4]); wires(c, s->r, &s->wire, &s->wires);
        if (!s->r->lent && !s->r->nest && (int)j->v[3]->len != s->r->dims) refuse(c, "%s has %d places and is given %zu", s->r->name, s->r->dims, j->v[3]->len);
        if (s->r->own && s->r->dims == 1 && s->r->whole) s->f = s_act1;
        return s;
    }
    if (!strcmp(kind, "swap") || !strcmp(kind, "trade")) {
        const int trade = kind[0] == 't';
        s->f = trade ? s_trade : s_swap;
        s->r = reg_of(c, j->v[1]->s); s->ix = exs(c, j->v[2]); wires(c, s->r, &s->wire, &s->wires);
        if (trade) { s->a = to(I64, ex(c, j->v[3])); s->b = to(I64, ex(c, j->v[6])); }
        s->q = reg_of(c, j->v[trade ? 4 : 3]->s); s->jx = exs(c, j->v[trade ? 5 : 4]); wires(c, s->q, &s->wire2, &s->wires2);
        return s;
    }
    s->s = need(sizeof *s->s);
    if (!strcmp(kind, "when")) { s->f = s_when; s->a = ex(c, j->v[1]); s->s[0] = st(c, j->v[2]); return s; }
    if (!strcmp(kind, "let")) {
        s->f = s_let; s->a = ex(c, j->v[2]);
        const int names = c->names, slots = c->slots; s->slot = slot(c, 1);
        c->name[c->names++] = (Name){j->v[1]->s, s->slot, s->a->t, NULL};
        s->s[0] = st(c, j->v[3]); c->names = names; c->slots = slots;
        return s;
    }
    if (!strcmp(kind, "each")) {
        s->f = s_each; s->up = j->v[1]->k == J_TRUE; s->a = ex(c, j->v[3]);
        const int names = c->names, slots = c->slots; s->slot = slot(c, 1);
        c->name[c->names++] = (Name){j->v[2]->s, s->slot, s->a->t == I32 ? I32 : I64, NULL};      // the name takes the width of its bound
        s->s[0] = st(c, j->v[4]); c->names = names; c->slots = slots;
        return s;
    }
    if (!strcmp(kind, "once")) {
        s->f = s_once; s->out = j->v[1]->k == J_TRUE; s->r = reg_of(c, j->v[2]->s); s->ix = exs(c, j->v[3]); wires(c, s->r, &s->wire, &s->wires);
        if (!s->r->clocked) refuse(c, "%s has no clock, so it can not be struck", s->r->name);
        const int names = c->names;                                 // the clock is read with the names of its places said as they are here
        for (size_t i = 0; i < s->r->index->len && i < j->v[3]->len; i++) c->name[c->names++] = (Name){s->r->index->v[i]->s, 0, 0, s->ix[i]};
        s->b = ex(c, s->r->clock); c->names = names;
        if (s->out) s->b = to(I64, s->b);
        s->z = s->r->before; s->tz = s->z > INT32_MIN && s->z <= INT32_MAX ? I32 : I64;
        s->a = ex(c, j->v[4]); s->s[0] = st(c, j->v[5]);
        return s;
    }
    if (!strcmp(kind, "lend")) {
        s->f = s_lend; s->r = reg_of(c, j->v[1]->s); s->wires = (int)j->v[2]->i; s->strung = j->v[3]->k == J_TRUE;
        const int slots = c->slots; s->wire = slot(c, s->wires);
        if (c->lents == 32) refuse(c, "thirty-two wires are borrowed at once and no more");
        c->lent[c->lents++] = (Lent){s->r, s->wire, s->wires};
        s->s[0] = st(c, j->v[4]); c->lents--; c->slots = slots;
        return s;
    }
    refuse(c, "%s is asked of a look, and a look is not written in glean. write what it finds as a law", j->v[1]->s);
}

#ifndef GLEAN_FREESTANDING
#include "code.h"                                 // a law as the machine's own code, written here for the processor it stands on

#endif

// ---------------------------------------------------------------- a program, read

// the fns of its world that an expression asks
static void asks_of(const World *w, const J *j, unsigned char *row) {
    const char *kind = j->v[0]->s;
    if (kind[0] == 'n' || kind[0] == 'v') return;
    const J *l = j->v[2];
    if (kind[0] != 'a' && !sign(j->v[1]->s, l->len)) for (size_t i = 0; i < w->fns; i++) if (!strcmp(w->fn[i].name, j->v[1]->s)) row[i] = 1;
    for (size_t i = 0; i < l->len; i++) asks_of(w, l->v[i], row);
}
static unsigned __int128 wide_of(const char *s) { unsigned __int128 v = 0; for (; isdigit((unsigned char)*s); s++) v = v * 10 + (unsigned)(*s - '0'); return v; }
static void read_world(World *w, const J *j) {
    w->name = at(j, "name")->s; w->key = strtoull(at(j, "key")->s, NULL, 10); w->closed = at(j, "closed")->k == J_TRUE; w->nested = at(j, "nested")->k == J_TRUE;
    const J *regs = at(j, "registers"), *fns = at(j, "fns");
    w->regs = regs->len; w->reg = need(sizeof *w->reg * (regs->len + 1)); w->fns = fns->len; w->fn = need(sizeof *w->fn * (fns->len + 1));
    if (!w->closed) die("%s is open: it has tables or looks that are written in c. the machine runs closed worlds. write  world %s closed where", w->name, w->name);
    size_t most = 1;
    for (size_t i = 0; i < regs->len; i++) {
        Reg *r = &w->reg[i]; const J *q = regs->v[i]; const char *type = at(q, "type")->s; const J *laid = at(q, "laid"), *clock = at(q, "clock");
        r->name = at(q, "name")->s; r->world = w; r->key = strtoull(at(q, "key")->s, NULL, 10); r->index = at(q, "index");
        r->sign = type[0] == 'i'; r->bytes = atoi(type + (r->sign ? 3 : 4)) / 8;
        r->ones = r->bytes == 8 ? UINT64_MAX : (UINT64_C(1) << (r->bytes * 8)) - 1;
        if (r->bytes != 1 && r->bytes != 2 && r->bytes != 4 && r->bytes != 8) die("%s: %s is kept as %s, which is no number of the machine", w->name, r->name, type);
        r->t = r->bytes == 8 ? (r->sign ? I64 : U64) : r->bytes == 4 && !r->sign ? U32 : I32;
        r->lo = strtoll(at(q, "from")->s, NULL, 10); r->m = wide_of(at(q, "numbers")->s);
        const int bits = r->bytes * 8;
        r->whole = r->m == (unsigned __int128)1 << bits && r->lo == (r->sign ? (int64_t)(UINT64_MAX << (bits - 1)) : 0);
        r->masked = !r->whole && r->lo == 0 && r->m && !(r->m & (r->m - 1)); r->mask = (uint64_t)(r->m - 1);
        r->own = at(q, "own")->k == J_TRUE; r->lent = at(q, "lent")->k == J_TRUE; r->nest = at(q, "nest")->k == J_TRUE;
        if (is(clock, J_ARR)) { r->clocked = 1; r->before = strtoll(clock->v[0]->s, NULL, 10); r->clock = clock->v[1]; }
        if (!r->own && !r->lent && !r->nest) die("%s: %s is laid in c. the machine runs closed worlds", w->name, r->name);
        if (!r->own) continue;
        if (laid->len > 8 || !laid->len) die("%s: %s is laid in %zu directions, and the machine lays one to eight", w->name, r->name, laid->len);
        size_t cells = 1; r->dims = (int)laid->len;
        for (size_t d = 0; d < laid->len; d++) { if (laid->v[d]->i <= 0) die("%s: %s is laid with no places", w->name, r->name); r->dim[d] = (uint64_t)laid->v[d]->i; cells *= (size_t)r->dim[d]; }
        if (w->bytes % (size_t)r->bytes) die("%s: there is a gap before %s. every byte of a world is a register's", w->name, r->name);
        r->off = w->bytes; w->bytes += cells * (size_t)r->bytes; if ((size_t)r->bytes > most) most = (size_t)r->bytes;
        const char *on = str(at(q, "on"));
        if (!on) continue;
        int k = 1; while (k < PORTS && strcmp(PORT_NAME[k], on)) k++;
        if (k == PORTS) die("%s: %s is on %s, and the machine has no such port. its ports are light, sound and touch", w->name, r->name, on);
        if (w->nested) die("%s: %s is on %s. a port is of a closed world, where every byte is laid", w->name, r->name, on);
        if (Pt[k].reg) die("%s and %s are both on %s. one register stands on a port", Pt[k].reg->name, r->name, on);
        const int fits = k == LIGHT ? r->dims == 2 && r->bytes == 4 && !r->sign && r->whole
                       : k == SOUND ? (r->dims == 1 || r->dims == 2) && (r->bytes == 2 || r->bytes == 4) && r->sign && r->whole
                       : (r->dims == 2 || r->dims == 3) && r->dim[r->dims - 2] == 16 && r->dim[r->dims - 1] == 4 && r->bytes == 4 && r->sign && r->whole;
        if (!fits) die(k == LIGHT ? "%s: %s is on light: it is written  name[y < rows, x < columns] : u32  one word for each pixel"
                     : k == SOUND ? "%s: %s is on sound: it is written  name[k < places] : i16  or  name[k < places, c < channels] : i16"
                     : "%s: %s is on touch: it is written  name[f < 16, k < 4] : i32  sixteen points of four words, or  name[s < dates, f < 16, k < 4] : i32  as they stand and as they stood", w->name, r->name);
        r->port = k; Pt[k].reg = r; Pt[k].size = cells * (size_t)r->bytes;
    }
    if (w->bytes % most) die("%s: there is a gap at its end. every byte of a world is a register's", w->name);
    if (w->nested && w->bytes > 4096) die("%s: a nested cursor is 4096 bytes and no more", w->name);
    w->room = (w->bytes + 7) & ~(size_t)7; w->mem = need(w->room + 8);
    for (size_t i = 0; i < fns->len; i++) { Fn *f = &w->fn[i]; f->name = at(fns->v[i], "name")->s; f->world = w; f->args = at(fns->v[i], "args"); f->text = at(fns->v[i], "body"); }
    // a fn asks itself where its asking comes round to it, directly or through the fns it asks. such a fn is asked as a call, and
    // every other is said where it is asked
    const size_t n = w->fns; unsigned char *reach = need(n * n + 1);
    for (size_t i = 0; i < n; i++) asks_of(w, w->fn[i].text, reach + i * n);
    for (size_t k = 0; k < n; k++) for (size_t i = 0; i < n; i++) if (reach[i * n + k]) for (size_t j = 0; j < n; j++) reach[i * n + j] |= reach[k * n + j];
    for (size_t i = 0; i < n; i++) w->fn[i].itself = reach[i * n + i];
    free(reach);
}
static World *world_of(const char *name) { for (size_t i = 0; i < nworlds; i++) if (!strcmp(worlds[i].name, name)) return &worlds[i]; die("%s is not a world that is written here", name); return NULL; }
static void read_law(Law *l, const J *j) {
    const J *given = at(j, "given");
    l->name = at(j, "name")->s; l->world = world_of(at(j, "world")->s); l->given = (int)given->len;
    if (at(j, "named")->k != J_TRUE) die("%s is given in c. the machine does a law that names what it is given, as  law %s(a, b) of %s", l->name, l->name, l->world->name);
    Ctx c = {.world = l->world, .law = l->name};
    for (int i = 0; i < l->given; i++) c.name[c.names++] = (Name){given->v[i]->s, slot(&c, 1), I64, NULL};
    l->step = st(&c, at(j, "step")); l->back = st(&c, at(j, "back"));
    l->slots = c.top; l->env = need(sizeof *l->env * (size_t)(c.top + 1));
}
static void read_steps(Ctx *c, const J *l, Jo **out, size_t *len, const char *journey) {
    Jo *v = need(sizeof *v * (l->len + 1)); *out = v; *len = l->len;
    for (size_t i = 0; i < l->len; i++) {
        const J *j = l->v[i]; const char *kind = j->v[0]->s; Jo *o = &v[i];
        if (!strcmp(kind, "go")) {
            o->kind = 0; o->back = j->v[2]->k == J_TRUE; o->n = (int)j->v[3]->len; o->num = need(sizeof *o->num * (size_t)(o->n + 1));
            for (o->law = 0; o->law < nlaws && strcmp(laws[o->law].name, j->v[1]->s); o->law++) {}
            if (o->law == nlaws) die("%s: %s is not a law that is written here", journey, j->v[1]->s);
            if (o->n != laws[o->law].given || o->n > FIELDS - 1) die("%s: %s takes %d numbers and is given %d, and an instruction carries seven", journey, j->v[1]->s, laws[o->law].given, o->n);
            for (int k = 0; k < o->n; k++) o->num[k] = to(I64, ex(c, j->v[3]->v[k]));
        } else if (!strcmp(kind, "each")) {
            o->kind = 1; o->count = to(I64, ex(c, j->v[2]));
            const int names = c->names, slots = c->slots; o->slot = slot(c, 1);
            if (*j->v[1]->s) c->name[c->names++] = (Name){j->v[1]->s, o->slot, I64, NULL};
            read_steps(c, j->v[3], &o->body, &o->len, journey); c->names = names; c->slots = slots;
        } else if (!strcmp(kind, "cross")) {
            int k = 1; while (k < PORTS && strcmp(PORT_NAME[k], j->v[1]->s)) k++;
            if (k == PORTS || !Pt[k].reg) die("%s: nothing here is on %s. a register stands on a port as  name[places] : numbers on %s", journey, j->v[1]->s, j->v[1]->s);
            o->kind = 3; o->law = (size_t)k;
        } else { o->kind = 2; read_steps(c, j->v[1], &o->body, &o->len, journey); }
    }
}
static void read_program(const char *text) {
    const char *why; const J *j = json(text, &why);
    if (!j) die("what the machine was handed is not whole: %s", why);
    const J *w = at(j, "worlds"), *l = at(j, "laws"), *o = at(j, "journeys");
    nworlds = w->len; worlds = need(sizeof *worlds * (w->len + 1)); for (size_t i = 0; i < w->len; i++) read_world(&worlds[i], w->v[i]);
    nlaws = l->len; laws = need(sizeof *laws * (l->len + 1)); for (size_t i = 0; i < l->len; i++) read_law(&laws[i], l->v[i]);
    njourneys = o->len; journeys = need(sizeof *journeys * (o->len + 1));
    for (size_t i = 0; i < o->len; i++) {
        Journey *y = &journeys[i]; y->name = at(o->v[i], "name")->s;
        Ctx c = {.law = y->name};
        read_steps(&c, at(o->v[i], "steps"), &y->step, &y->len, y->name); y->slots = c.top;
    }
}

// ---------------------------------------------------------------- a journey, gone on

// one instruction, as the page shows it: the law is done or undone, and the cursor steps the same way the journey is read
static void act(const uint64_t *f) {
    if (f[0] == ROUND) {                    // a round opens where the reading meets it first and closes where it meets it again
        if (f[1] ^ (uint64_t)M.back) { if (M.depth && M.was[--M.depth] != M.cursor.root[0]) M.lost++; }
        else { if (M.depth == DEEP) stop("rounds are %d deep and no deeper", DEEP); M.was[M.depth++] = M.cursor.root[0]; }
        return;
    }
    if (f[0] == PORT) {                     // the six words change the register where they land. laid twice they are nothing, so the way back is the same
        const int k = (int)(f[1] >> 56); const Reg *r = Pt[k].reg; const size_t off = (size_t)(f[1] & (UINT64_MAX >> 8));
        unsigned char *at = r->world->mem + r->off; const unsigned char *d = (const unsigned char *)(f + 2);
        M.law = PORT_NAME[k];
        for (size_t i = 0; i < SPAN && off + i < Pt[k].size; i += (size_t)r->bytes) {
            uint64_t old = 0, change = 0; memcpy(&old, at + off + i, (size_t)r->bytes); memcpy(&change, d + i, (size_t)r->bytes);
            if (change) store(r, at + off + i, old ^ change);
        }
    } else {
        Law *l = &laws[f[0] >> 1]; const int back = (int)(f[0] & 1) ^ M.back;
        for (int i = 0; i < l->given; i++) l->env[i] = f[1 + i];
        M.law = l->name; M.open = 0;
        if (M.coded) (back ? l->code_back : l->code)(l->env);
        else (back ? l->back : l->step)->f(back ? l->back : l->step, l->env);
    }
    const uint64_t delta = standing() ^ M.cursor.root[0];
    if (M.back) glean_step_back(&M.cursor, (int64_t)delta); else { glean_step(&M.cursor, (int64_t)delta); M.count++; }
    qr_put(&M.page, ROOT, M.cursor.root[0]); qr_put(&M.page, CLOCK, M.cursor.clock[0]); qr_put(&M.page, SEEN, M.cursor.seen[0]);
}
static int fill(void *ctx, uint32_t offset, uint64_t word) {
    qr_page *p = ctx; const unsigned i = START + offset;
    if (qr_read(p, i)) return 1;
    qr_put(p, i, word);
    return qr_read(p, i) != word;
}
// the window: what is held goes through the bank into the page, is done there, and is taken out again
static void pass(void) {
    const unsigned n = (unsigned)M.held; M.held = 0;
    if (!n) return;
    const char *err = pbit_visit_window(M.window, n * FIELDS, fill, &M.page);
    if (err) stop("%s", err);
    qr_put(&M.page, COUNT, n);
    if (!qr_intact(&M.page)) stop("the page is not whole on the way in");
    M.words += n * FIELDS;
    for (unsigned i = 0; i < n; i++) {
        uint64_t f[FIELDS];
        for (unsigned k = 0; k < FIELDS; k++) f[k] = qr_read(&M.page, START + FIELDS * i + k);
        act(f);
    }
    if (qr_read(&M.page, COUNT) != n || !qr_intact(&M.page)) stop("the page is not whole on the way out");
    for (unsigned k = 0; k < n * FIELDS; k++) {
        const uint64_t v = qr_read(&M.page, START + k) ^ M.window[k];
        if (v) stop("an instruction changed while it was done");
        qr_put(&M.page, START + k, v);
    }
    qr_put(&M.page, COUNT, qr_read(&M.page, COUNT) ^ n);
}
static void hand(uint64_t law, const uint64_t *given, int n) {
    uint64_t *f = M.window + FIELDS * M.held;
    memset(f, 0, sizeof *f * FIELDS); f[0] = law;
    for (int i = 0; i < n; i++) f[1 + i] = given[i];
    if (++M.held == BLOCK) pass();
}
// a crossing. light and sound go out as they stand. touch is brought to the device's plane of this crossing, or on the way back to
// the plane before it, forty-eight bytes to an instruction wherever the two differ. past the last plane the glass stays as it is.
// a register that holds several planes has the glass as it stands in the first and as it stood one crossing before in each next.
// no law writes what stands on touch, so what the way back finds there is what the way out left, and the planes say the rest
static void cross(int k, int back) {
    const Reg *r = Pt[k].reg; unsigned char *at = r->world->mem + r->off; const size_t size = Pt[k].size;
    Pt[k].times++;
    if (k != TOUCH) {
#ifdef GLEAN_HOSTED
        extern const char *glean_present(int, const void *, size_t);
        const char *error = glean_present(k, at, size);
        if (error) stop("%s", error);
#endif
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
        if (k == LIGHT && screen.path) {
            const char *error = screen_present(&screen, at);
            if (error) stop("screen %s: %s", screen.path, error);
            Pt[k].bytes += size;
            return;
        }
#endif
#ifdef GLEAN_NATIVE_PCM
        if (k == SOUND && pcm.path) {
            const char *error = pcm_submit(&pcm, at, size / PCM_FRAME_BYTES);
            if (error) stop("audio %s: %s", pcm.path, error);
            Pt[k].bytes += size;
            return;
        }
#endif
        if (!Pt[k].f) return;
        if (fwrite(at, 1, size, Pt[k].f) != size) stop("%s can not be written to %s", PORT_NAME[k], Pt[k].path);
        Pt[k].bytes += size;
        return;
    }
#ifdef GLEAN_NATIVE_TABLET
    if (tablet.path && !back && Pt[k].crossed == UINT64_MAX)
        stop("the held glass has too many crossings for the machine cursor");
#endif
    const uint64_t seen = back ? --Pt[k].crossed : Pt[k].crossed++;
#ifdef GLEAN_NATIVE_TABLET
    // the physical contact is observed only once. the held plane stays in the committed world
    // until the first crossing is undone, where the pre-contact plane is zero.
    if (tablet.path && seen) return;
#endif
    const int64_t d = (int64_t)seen;
    unsigned char *to = need(size);
#ifdef GLEAN_NATIVE_TABLET
    if (tablet.path) {
        if (!back) {
            const char *error = tablet_sample(&tablet, to);
            if (error) { free(to); stop("tablet %s: %s", tablet.path, error); }
        }
    } else
#endif
    for (size_t s = 0; s < size / GLASS; s++) {
        const int64_t want = (back ? d - 1 : d) - (int64_t)s, has = want < (int64_t)Pt[k].planes ? want : (int64_t)Pt[k].planes - 1;
        if (want >= 0 && has >= 0 && (fseek(Pt[k].f, (long)(has * GLASS), SEEK_SET) || fread(to + s * GLASS, 1, GLASS, Pt[k].f) != GLASS)) stop("touch can not be read from %s", Pt[k].path);
    }
    const size_t spans = (size + SPAN - 1) / SPAN;
    for (size_t s = 0; s < spans; s++) {                  // on the way back the last span is laid first, as every instruction is undone from the end
        const size_t off = (back ? spans - 1 - s : s) * SPAN, n = size - off < SPAN ? size - off : SPAN; uint64_t w[FIELDS - 1] = {(uint64_t)k << 56 | off};
        if (!memcmp(at + off, to + off, n)) continue;
        for (size_t i = 0; i < n; i++) ((unsigned char *)(w + 1))[i] = at[off + i] ^ to[off + i];
        hand(PORT, w, FIELDS - 1); Pt[k].given++;
    }
    pass();
    free(to);
}
// a journey read from its start, or from its end
static void go(const Jo *v, size_t len, int back, uint64_t *e) {
    for (size_t i = 0; i < len; i++) {
        const Jo *o = &v[back ? len - 1 - i : i];
        if (o->kind == 0) { uint64_t given[FIELDS - 1]; for (int k = 0; k < o->n; k++) given[k] = o->num[k]->f(o->num[k], e); hand(o->law << 1 | (uint64_t)o->back, given, o->n); }
        else if (o->kind == 1) {
            const int64_t end = (int64_t)o->count->f(o->count, e);
            if (!back) for (int64_t x = 0; x < end; x++) { e[o->slot] = (uint64_t)x; go(o->body, o->len, 0, e); }
            else for (int64_t x = end; x-- > 0;) { e[o->slot] = (uint64_t)x; go(o->body, o->len, 1, e); }
        } else if (o->kind == 3) { pass(); cross((int)o->law, back); }
        else { const uint64_t side = (uint64_t)back; hand(ROUND, &side, 1); go(o->body, o->len, back, e); const uint64_t other = !back; hand(ROUND, &other, 1); }
    }
}
static int journey(const Journey *y) {
    for (size_t k = 0; k < nworlds; k++) { memset(worlds[k].mem, 0, worlds[k].room); worlds[k].stand = 0; }
    int reaches = 0;
    for (size_t k = 0; k < nworlds; k++) for (size_t i = 0; i < worlds[k].regs; i++) reaches |= worlds[k].reg[i].nest;
    M.nest = reaches ? glean_nest_new() : NULL;
    if (M.nest) glean_nest_bind(&M.token, M.nest);
    memset(&M.cursor, 0, sizeof M.cursor); qr_clear(&M.page);
    M.count = 0; M.lost = M.depth = M.held = 0; Pt[TOUCH].crossed = 0;
    uint64_t *e = need(sizeof *e * (size_t)(y->slots + 1));
    if (setjmp(M.out)) { fprintf(stderr, "%s: %s\n", y->name, M.why); return 1; }
    if (!pbit_window_empty()) stop("pbit asks for an empty, intact bank");
    M.back = 0; go(y->step, y->len, 0, e); pass();
    const uint64_t count = M.count, seen = M.cursor.seen[0];
    M.back = 1; go(y->step, y->len, 1, e); pass();
    int ok = 1, page = qr_intact(&M.page);
    for (unsigned i = 0; i < 128; i++) page &= !qr_read(&M.page, i);
    if (M.lost) ok = 0, fprintf(stderr, "%s: a round did not come back to where it began, %d times\n", y->name, M.lost);
    if (M.depth) ok = 0, fprintf(stderr, "%s: a round was left open\n", y->name);
    if (M.cursor.root[0] || M.cursor.clock[0] || M.cursor.seen[0]) ok = 0, fprintf(stderr, "%s: the cursor kept root %016" PRIx64 ", clock %" PRIu64 ", seen %016" PRIx64 "\n", y->name, M.cursor.root[0], M.cursor.clock[0], M.cursor.seen[0]);
    if (!page) ok = 0, fprintf(stderr, "%s: the page is not nothing again\n", y->name);
    if (!pbit_window_empty()) ok = 0, fprintf(stderr, "%s: the bank is not empty again\n", y->name);
    for (size_t k = 0; k < nworlds; k++) {
        size_t kept = 0; for (size_t i = 0; i < worlds[k].room; i++) kept += !!worlds[k].mem[i];
        if (kept || worlds[k].stand || stand_of(&worlds[k])) ok = 0, fprintf(stderr, "%s: %s kept %zu bytes\n", y->name, worlds[k].name, kept);
    }
    if (M.nest) { if (glean_nest_kept(M.nest)) ok = 0, fprintf(stderr, "%s: the nest kept %" PRIu64 " halves\n", y->name, glean_nest_kept(M.nest)); glean_nest_end(M.nest); M.nest = NULL; }
    printf("%s: %" PRIu64 " instructions, seen %016" PRIx64 ", %s\n", y->name, count, seen, ok ? "returned" : "LOST"); fflush(stdout);
    free(e);
    return !ok;
}

#ifndef GLEAN_FREESTANDING
// every journey that was asked for, on the stack the run was given. the floor is how far down that stack may go: its depth, less
// room for the machine's own steps
static struct { int names; char **name; int bad; size_t room; } Went;
static void *goes(void *none) {
    (void)none;
    volatile char here = 0;
    const uintptr_t top = (uintptr_t)&here;
#if defined(_WIN32)
    ULONG_PTR lower = 0, upper = 0;
    GetCurrentThreadStackLimits(&lower, &upper);
    if (!(lower <= top && top < upper)) die("the live machine stack is outside the windows limits");
    Went.room = upper - lower;
    const size_t kept = Went.room >= (size_t)4 << 20 ? (size_t)1 << 20 : Went.room / 4;
    const uintptr_t floor = lower + kept;
    if (floor > top) die("the windows machine stack has insufficient room");
    M.floor = floor;
#ifdef GLEAN_STACK_OBSERVE
    fprintf(stderr, "windows stack: %zu bytes in the reported stack span, %zu bytes kept below the machine\n", Went.room, kept);
#endif
#else
    const size_t kept = Went.room >= (size_t)4 << 20 ? (size_t)1 << 20 : Went.room / 4;
    M.floor = top > Went.room - kept ? top - (Went.room - kept) : 0;
#endif
    for (size_t i = 0; i < njourneys; i++) {
        int asked = !Went.names; for (int k = 0; k < Went.names; k++) asked |= !strcmp(journeys[i].name, Went.name[k]);
        if (asked) Went.bad |= journey(&journeys[i]);
    }
    return NULL;
}
#if defined(_WIN32)
static DWORD WINAPI windows_goes(LPVOID unused) {
    goes(unused);
    return 0;
}

static void windows_journeys(void) {
    for (int shift = 32; shift >= 30; shift -= 2) {
        HANDLE thread = CreateThread(NULL, (SIZE_T)1 << shift, windows_goes, NULL,
                                     STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
        if (!thread) continue;
        const DWORD joined = WaitForSingleObject(thread, INFINITE);
        const BOOL closed = CloseHandle(thread);
        if (joined != WAIT_OBJECT_0 || !closed) die("the windows machine thread could not be joined");
        return;
    }
    goes(NULL);
}
#endif

// what glean was handed in the file at `said`, gone on: every journey, or the ones that are named
int glean_goes_text(const char *text, int names, char **name) {
    const union { uint16_t v; uint8_t b[2]; } little = {1};
    if (!little.b[0]) die("this machine keeps the last byte of a number first, and the worlds of glean are laid the other way");
    read_program(text);
    for (int k = 0; k < names; k++) if (!strcmp(name[k], "--code")) {        // the code of the laws is said, and no journey is gone on
        if (!code_program()) die("the laws can not be done as the machine's own code here: %s", code_why());
        code_said(k + 1 < names ? name[k + 1] : NULL);                       // a file named after it keeps the bytes
#if defined(GLEAN_WIN_SYSV) && !defined(GLEAN_WALKS)
        code_release();
#endif
        return 0;
    }
    if (!njourneys) { fprintf(stderr, "there is no journey in it. a journey is written  journey name { law(numbers) ... }\n"); return 1; }
    int bound = 0, kept = 0, walked = 0, coded = 0;       // --light FILE, --sound FILE and --touch FILE say what stands for each device. the rest are journeys
    for (int k = 0; k < names; k++) {
        if (!strcmp(name[k], "--walked")) { walked = 1; continue; }          // the laws are walked, step by step
        if (!strcmp(name[k], "--coded")) { coded = 1; continue; }            // the laws are done as the machine's own code, or the run is refused
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
        if (!strcmp(name[k], "--screen")) {
            if (k + 1 == names) die("--screen is followed by a linux framebuffer device");
            if (!Pt[LIGHT].reg) die("nothing here is on light");
            if (screen.path || Pt[LIGHT].path) die("light is given two endpoints");
            screen.path = name[++k]; bound = 1; continue;
        }
#endif
#ifdef GLEAN_NATIVE_PCM
        if (!strcmp(name[k], "--audio")) {
            if (k + 1 == names) die("--audio is followed by a linux pcm playback device");
            if (!Pt[SOUND].reg) die("nothing here is on sound");
            if (pcm.path || Pt[SOUND].path) die("sound is given two endpoints");
            pcm.path = name[++k]; bound = 1; continue;
        }
#endif
#ifdef GLEAN_NATIVE_TABLET
        if (!strcmp(name[k], "--tablet")) {
            if (k + 1 == names) die("--tablet is followed by a linux absolute input device");
            if (!Pt[TOUCH].reg) die("nothing here is on touch");
            if (tablet.path || Pt[TOUCH].path) die("touch is given two endpoints");
            tablet.path = name[++k]; bound = 1; continue;
        }
#endif
        int port = 1; while (port < PORTS && (strncmp(name[k], "--", 2) || strcmp(name[k] + 2, PORT_NAME[port]))) port++;
        if (port == PORTS) { if (!strncmp(name[k], "--", 2)) die("%s is not a port of the machine. its ports are --light, --sound and --touch", name[k]); name[kept++] = name[k]; continue; }
        if (k + 1 == names) die("%s is followed by the file that stands for the device", name[k]);
        if (!Pt[port].reg) die("nothing here is on %s. a register stands on a port as  name[places] : numbers on %s", PORT_NAME[port], PORT_NAME[port]);
        if (Pt[port].path) die("%s is given two files, and a port has one device", name[k]);
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
        if (port == LIGHT && screen.path) die("light is given two endpoints");
#endif
#ifdef GLEAN_NATIVE_PCM
        if (port == SOUND && pcm.path) die("sound is given two endpoints");
#endif
#ifdef GLEAN_NATIVE_TABLET
        if (port == TOUCH && tablet.path) die("touch is given two endpoints");
#endif
        Pt[port].path = name[++k];             // the file is named here and touched only once the whole request is read
        bound = 1;
    }
    names = kept;
    for (int k = 0; k < names; k++) { size_t i = 0; while (i < njourneys && strcmp(journeys[i].name, name[k])) i++; if (i == njourneys) die("%s is not a journey that is written here", name[k]); }
#ifdef GLEAN_NATIVE_PCM
    if (pcm.path) {
        const Reg *sound = Pt[SOUND].reg;
        if (sound->dims != 2 || sound->dim[1] != PCM_CHANNELS || sound->bytes != 2 || !sound->sign || !sound->whole)
            die("the linux pcm endpoint needs a whole signed 16 bit stereo plane");
        for (int k = 1; k < PORTS; k++)
            if (Pt[k].path && !strcmp(Pt[k].path, pcm.path)) die("two ports name the same endpoint");
    }
#endif
#if defined(GLEAN_NATIVE_PCM) && defined(GLEAN_LINUX_SCREEN)
    if (pcm.path && screen.path && !strcmp(pcm.path, screen.path))
        die("%s is given to --screen and to --audio, and a device has one port", pcm.path);
#endif
#ifdef GLEAN_NATIVE_TABLET
    if (tablet.path) {
        const Reg *glass = Pt[TOUCH].reg, *light = Pt[LIGHT].reg;
        if (glass->dims != 2 || Pt[TOUCH].size != GLASS)
            die("the linux held tablet endpoint needs one glass plane");
        if (!light || !light->dim[0] || !light->dim[1] ||
            light->dim[0] > UINT32_C(8388608) || light->dim[1] > UINT32_C(8388608))
            die("the linux held tablet endpoint needs a light extent that fits the signed glass coordinates");
        for (int k = 1; k < PORTS; k++)
            if (Pt[k].path && !strcmp(Pt[k].path, tablet.path)) die("two ports name the same endpoint");
#if defined(GLEAN_LINUX_SCREEN)
        if (screen.path && !strcmp(screen.path, tablet.path)) die("two ports name the same endpoint");
#endif
#ifdef GLEAN_NATIVE_PCM
        if (pcm.path && !strcmp(pcm.path, tablet.path)) die("two ports name the same endpoint");
#endif
        tablet.width = light->dim[1];
        tablet.height = light->dim[0];
    }
#endif
    if (walked && coded) die("--walked and --coded are two ways of doing a law, and a run takes one");
    M.coded = !walked && code_program();
    if (coded && !M.coded) die("the laws can not be done as the machine's own code here: %s", code_why());
    for (int k = 1; k < PORTS; k++) for (int j = 1; j < k; j++) if (Pt[k].path && Pt[j].path && !strcmp(Pt[k].path, Pt[j].path))
        die("%s is given to --%s and to --%s, and a device has one port", Pt[k].path, PORT_NAME[j], PORT_NAME[k]);
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
    if (screen.path) for (int k = 1; k < PORTS; k++) {
        if (Pt[k].path && !strcmp(screen.path, Pt[k].path))
            die("%s is given to --screen and to --%s, and a device has one port", screen.path, PORT_NAME[k]);
    }
#endif
    // the whole request is read and nothing in it is refused. only now is a file touched: the glass is opened and measured first,
    // and then what the machine writes. every file it writes is opened as it stands, and made where it is not there, before any
    // of them is emptied. so a request that is refused leaves every file as it stood and makes none: a file that was made for
    // it is taken away again
    if (Pt[TOUCH].path) {
        Pt[TOUCH].f = fopen(Pt[TOUCH].path, "rb");
        if (!Pt[TOUCH].f) die("%s can not be opened", Pt[TOUCH].path);
        fseek(Pt[TOUCH].f, 0, SEEK_END); const long all = ftell(Pt[TOUCH].f);
        if (all < 0 || all % GLASS) die("%s is not a whole number of planes. a plane of touch is %d bytes", Pt[TOUCH].path, GLASS);
        Pt[TOUCH].planes = (uint64_t)all / GLASS;
    }
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
    if (screen.path) {
        const Reg *light = Pt[LIGHT].reg;
        const char *error = screen_open(&screen, light->dim[1], light->dim[0]);
        if (error) die("screen %s: %s", screen.path, error);
    }
#endif
#ifdef GLEAN_NATIVE_PCM
    if (pcm.path) {
        const char *error = pcm_open(&pcm);
        if (error) die("audio %s: %s", pcm.path, error);
    }
#endif
#ifdef GLEAN_NATIVE_TABLET
    if (tablet.path) {
        const char *error = tablet_open(&tablet);
        if (error) die("tablet %s: %s", tablet.path, error);
    }
#endif
    int made[PORTS] = {0};
    for (int k = 1; k < PORTS; k++) if (k != TOUCH && Pt[k].path) {
        made[k] = access(Pt[k].path, F_OK) != 0;
        Pt[k].f = fopen(Pt[k].path, "ab");
        if (!Pt[k].f) {
            for (int j = 1; j < k; j++) if (made[j]) { fclose(Pt[j].f); remove(Pt[j].path); }
            die("%s can not be opened", Pt[k].path);
        }
    }
    for (int k = 1; k < PORTS; k++) if (k != TOUCH && Pt[k].f && ftruncate(fileno(Pt[k].f), 0)) clearerr(Pt[k].f);   // a device that has no length is written as it is
    pbit_init(1, 51);
    // the journeys are gone on with a stack of their own, four gibibytes of addresses that cost nothing until they are stood on, so
    // that how deep a fn asks itself is the language's to say (2^20) and not the shell's. where the system gives no such stack, one
    // of a gibibyte is asked for, and failing that they are gone on where the machine stands
    Went.names = names; Went.name = name; Went.bad = 0;
#ifdef GLEAN_HOSTED
    // The device window belongs to the calling thread. Only the fixed stage runs here.
    extern int glean_live_stage;
    if (glean_live_stage) { Went.room = (size_t)1 << 20; goes(NULL); goto returned; }
#endif
#if defined(_WIN32)
    windows_journeys();
#else
    pthread_attr_t how; pthread_t own; int gone = 0;
    for (int shift = 32; !gone && shift >= 30; shift -= 2) {
        Went.room = (size_t)1 << shift;
        void *stack = mmap(NULL, Went.room, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (stack == MAP_FAILED) continue;
        if (!pthread_attr_init(&how)) {
            if (!pthread_attr_setstack(&how, stack, Went.room) && !pthread_create(&own, &how, goes, NULL)) { pthread_join(own, NULL); gone = 1; }
            pthread_attr_destroy(&how);
        }
        munmap(stack, Went.room);
    }
    if (!gone) {
        struct rlimit r; Went.room = (size_t)8 << 20;
        if (!getrlimit(RLIMIT_STACK, &r) && r.rlim_cur != RLIM_INFINITY && r.rlim_cur < Went.room) Went.room = (size_t)r.rlim_cur;
        goes(NULL);
    }
#endif
#ifdef GLEAN_HOSTED
returned: ;
#endif
#if defined(GLEAN_WIN_SYSV) && !defined(GLEAN_WALKS)
    code_release();
#endif
    const int bad = Went.bad;
#ifdef GLEAN_NATIVE_TABLET
    if (tablet.path && close(tablet.fd)) die("tablet %s: %s", tablet.path, strerror(errno));
#endif
#ifdef GLEAN_NATIVE_PCM
    if (pcm.path) {
        const char *error = pcm_close(&pcm, bad || M.wrong);
        if (error) die("audio %s: %s", pcm.path, error);
    }
#endif
#if defined(__linux__) && defined(GLEAN_LINUX_SCREEN)
    if (screen.path) {
        const char *error = screen_close(&screen);
        if (error) die("screen %s: %s", screen.path, error);
    }
#endif
    for (int k = 1; k < PORTS; k++) if (Pt[k].f && fclose(Pt[k].f) && k != TOUCH) die("%s can not be written", Pt[k].path);
    if (bound) printf("the ports: light crossed %" PRIu64 " times and gave %" PRIu64 " bytes, sound crossed %" PRIu64 " times and gave %" PRIu64 " bytes, touch crossed %" PRIu64 " times and gave %" PRIu64 " instructions\n",
                      Pt[LIGHT].times, Pt[LIGHT].bytes, Pt[SOUND].times, Pt[SOUND].bytes, Pt[TOUCH].times, Pt[TOUCH].given);
    if (coded) printf("the laws: %zu done as the machine's own code, %zu bytes for %s\n", nlaws, code_bytes(), code_for());
    printf("the machine: %" PRIu64 " words through a bank of %u bytes and a page of %zu, %" PRIu64 " numbers were asked for and %" PRIu64 " of them were wrong\n",
           M.words, (unsigned)pbit_resident_slab_bytes(), sizeof M.page, M.asked, M.wrong);
    return bad || M.wrong;
}

int glean_goes(const char *said, int names, char **name) {
    char *text = slurp(said, NULL);
    if (!text) die("what the machine was handed can not be read");
    return glean_goes_text(text, names, name);
}
#endif
