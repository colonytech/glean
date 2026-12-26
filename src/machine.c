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
// laws are compiled once at load time into a flat L1i-resident register bytecode executed by a computed-goto VM (with portable
// switch fallback), and per-world digests use deferred dirty-cell shadow tracking flushed at standing() checkpoints.
#include "../tools/tool.h"
#include <inttypes.h>
#include <setjmp.h>
#define GLEAN_NEST_HERE
#include "glean/nest.h"
#include "qbit/boundary.h"
#include "pbit/pbit_window.h"
#include "glean_machine.inc"                     // what glean printed of src/machine.glean: the words every law may use, and the cursor's own step

enum { I32, U32, I64, U64 };                     // what a number is, in the order two of them are made one: the later of the two
enum { ADD, SUB, FLIP, TURN };
enum { FIELDS = 8, BLOCK = 15, SEEN = START + FIELDS * BLOCK, DEEP = 64 };
_Static_assert(START + FIELDS * BLOCK < 128, "fifteen instructions of eight words fit the window of the page, and what was seen has a word after them");
#define ROUND UINT64_MAX                         // an instruction that is no law: a round opens or closes

typedef struct World World;
typedef struct Reg Reg;
typedef struct Fn Fn;
typedef struct Node Node;
typedef struct Step Step;
typedef struct VmProg VmProg;

// ---------------------------------------------------------------- compact arena for VM / AST objects

typedef struct ArenaChunk { struct ArenaChunk *next; size_t used, cap; _Alignas(16) unsigned char data[]; } ArenaChunk;
static ArenaChunk *vm_arena;

static void *vm_alloc(size_t n) {
    n = (n + 15u) & ~(size_t)15u;
    if (!n) n = 16;
    if (!vm_arena || vm_arena->used + n > vm_arena->cap) {
        size_t cap = n > 65536u ? n : 65536u;
        ArenaChunk *c = calloc(1, sizeof *c + cap);
        if (!c) die("out of memory");
        c->cap = cap;
        c->next = vm_arena;
        vm_arena = c;
    }
    void *p = vm_arena->data + vm_arena->used;
    vm_arena->used += n;
    return p;
}

static void vm_arena_release(ArenaChunk *c) {
    if (!c) return;
    ArenaChunk *next = c->next;
    free(c);
    vm_arena_release(next);
}

static void vm_arena_free(void) {
    vm_arena_release(vm_arena);
    vm_arena = NULL;
}

// ---------------------------------------------------------------- IR & world structures

enum NodeKind {
    NK_NUM, NK_VAR, NK_I32, NK_U32,
    NK_ADD_W, NK_ADD_I, NK_ADD_U,
    NK_SUB_W, NK_SUB_I, NK_SUB_U,
    NK_MUL_W, NK_MUL_I, NK_MUL_U,
    NK_BAND, NK_BXOR, NK_BOR,
    NK_SHL_I, NK_SHL_U, NK_SHL_W,
    NK_SHR_I, NK_SHR_U, NK_SHR_L, NK_SHR_W,
    NK_LT_S, NK_LT_U, NK_LE_S, NK_LE_U,
    NK_GT_S, NK_GT_U, NK_GE_S, NK_GE_U,
    NK_EQ, NK_NE,
    NK_DIV_I, NK_DIV_U, NK_DIV_L, NK_DIV_W,
    NK_MOD_I, NK_MOD_U, NK_MOD_L, NK_MOD_W,
    NK_AND, NK_OR, NK_NOT,
    NK_NEG_W, NK_NEG_I, NK_NEG_U,
    NK_INV_W, NK_INV_U,
    NK_IF, NK_CALL, NK_GIVEN,
    NK_WORD1, NK_WORD2, NK_WORD3,
    NK_LAID1, NK_LAID, NK_NEST, NK_WIRE
};

enum StepKind {
    SK_SKIP, SK_SEQ, SK_ACT, SK_ACT1, SK_SWAP, SK_TRADE,
    SK_WHEN, SK_LET, SK_EACH, SK_ONCE, SK_LEND
};

struct Reg {
    const char *name; World *world;
    int bytes, sign, t;                          // how it is kept, and what it is when it is read
    int64_t lo; unsigned __int128 m; int whole, masked; uint64_t mask, ones;
    int dims; uint64_t dim[8]; size_t off, cells;
    int own, lent, nest; uint64_t key;
    int clocked; int64_t before; const J *clock; const J *index;
    int dirty; size_t dirty_lo, dirty_hi;        // deferred stand digest dirty span [dirty_lo, dirty_hi)
};
struct Fn { const char *name; World *world; const J *args, *text; const Node *body; VmProg *prog; int n, made, making, slots; };
struct World { const char *name; uint64_t key; int closed, nested; Reg *reg; size_t regs; Fn *fn; size_t fns; unsigned char *mem, *shadow; size_t bytes, room; uint64_t stand; int dirty; };
struct Node { int kind, t, is_u31; const Node *a, *b, *c; uint64_t k; Reg *r; const Node **ix; int n, slot, wire, wires; int *into; Fn *fn; void *call; };
struct Step { int kind; const Step **s; int n; const Node *a, *b, *c; Reg *r, *q; const Node **ix, **jx; int slot, act, up, out, strung, wire, wires, wire2, wires2, tz; int64_t z; };
typedef struct { const char *name; World *world; int given; const Step *step, *back; VmProg *fwd_prog, *back_prog; uint64_t *env; int slots; } Law;
typedef struct Jo Jo;
struct Jo { int kind; size_t law; int back, n, slot; const Node **num; const Node *count; Jo *body; size_t len; };
typedef struct { const char *name; Jo *step; size_t len; int slots; } Journey;

static World *worlds; static size_t nworlds;
static Law *laws; static size_t nlaws;
static Journey *journeys; static size_t njourneys;
static struct {
    glean_nest *nest; char token; glean_machine cursor; qr_page page;
    int back, lost, depth, held; uint64_t was[DEEP], window[FIELDS * BLOCK];
    uint64_t count, words, asked, wrong;
    jmp_buf out; char why[512]; const char *law;
} M;

// ---------------------------------------------------------------- what stops the machine

static _Noreturn void stop(const char *f, ...) {
    va_list a; va_start(a, f); vsnprintf(M.why, sizeof M.why, f, a); va_end(a);
    longjmp(M.out, 1);
}
static inline void ask(int so) { M.asked++; M.wrong += (uint64_t)(!so); }

// ---------------------------------------------------------------- what everything stands at (deferred dirty-cell digest)

static inline uint64_t fold(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }
static inline uint64_t term(uint64_t key, uint64_t at, uint64_t is) { return is ? fold(fold(key, at), is) : 0; }

// a world's places, each folded with where it is laid. nothing anywhere is 0
static uint64_t stand_of(const World *w) {
    uint64_t h = 0;
    for (size_t k = 0; k < w->regs; k++) {
        const Reg *r = &w->reg[k];
        const size_t cells = r->own ? r->cells : 0;
        for (size_t i = 0; i < cells; i++) {
            uint64_t v = 0;
            const size_t at = r->off + i * (size_t)r->bytes;
            memcpy(&v, w->mem + at, (size_t)r->bytes);
            h ^= term(w->key, at, v);
        }
    }
    return h;
}

static inline void mark_dirty(Reg *r, size_t idx) {
    if (!r->dirty) {
        r->dirty = 1;
        r->dirty_lo = idx;
        r->dirty_hi = idx + 1;
        r->world->dirty = 1;
    } else {
        if (idx < r->dirty_lo) r->dirty_lo = idx;
        if (idx >= r->dirty_hi) r->dirty_hi = idx + 1;
    }
}

static inline void mark_dirty_range(Reg *r, size_t lo, size_t hi) {
    if (lo >= hi) return;
    if (!r->dirty) {
        r->dirty = 1;
        r->dirty_lo = lo;
        r->dirty_hi = hi;
        r->world->dirty = 1;
    } else {
        if (lo < r->dirty_lo) r->dirty_lo = lo;
        if (hi > r->dirty_hi) r->dirty_hi = hi;
    }
}

static void flush_world(World *w) {
    uint64_t h = w->stand;
    const uint64_t wkey = w->key;
    for (size_t k = 0; k < w->regs; k++) {
        Reg *r = &w->reg[k];
        if (!r->dirty) continue;
        const size_t lo = r->dirty_lo, hi = r->dirty_hi, base = r->off;
        unsigned char *mem = w->mem + base;
        unsigned char *sh = w->shadow + base;
        if (r->bytes == 4) {
            const uint32_t *cur = (const uint32_t *)mem;
            uint32_t *old = (uint32_t *)sh;
            size_t i = lo;
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= hi; i += 4) {
                const uint32_t n0 = cur[i], o0 = old[i];
                const uint32_t n1 = cur[i + 1], o1 = old[i + 1];
                const uint32_t n2 = cur[i + 2], o2 = old[i + 2];
                const uint32_t n3 = cur[i + 3], o3 = old[i + 3];
                const uint32_t d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;
                if (!(d0 | d1 | d2 | d3)) continue;
                if (d0 && d1 && d2 && d3) {
                    old[i] = n0; old[i + 1] = n1; old[i + 2] = n2; old[i + 3] = n3;
                    const uint64_t a0 = fold(wkey, base + i * 4);
                    const uint64_t a1 = fold(wkey, base + (i + 1) * 4);
                    const uint64_t a2 = fold(wkey, base + (i + 2) * 4);
                    const uint64_t a3 = fold(wkey, base + (i + 3) * 4);
                    h0 ^= (fold(a0, o0) & (0 - (uint64_t)(o0 != 0))) ^ (fold(a0, n0) & (0 - (uint64_t)(n0 != 0)));
                    h1 ^= (fold(a1, o1) & (0 - (uint64_t)(o1 != 0))) ^ (fold(a1, n1) & (0 - (uint64_t)(n1 != 0)));
                    h2 ^= (fold(a2, o2) & (0 - (uint64_t)(o2 != 0))) ^ (fold(a2, n2) & (0 - (uint64_t)(n2 != 0)));
                    h3 ^= (fold(a3, o3) & (0 - (uint64_t)(o3 != 0))) ^ (fold(a3, n3) & (0 - (uint64_t)(n3 != 0)));
                } else {
                    if (d0) { old[i] = n0; const uint64_t a = fold(wkey, base + i * 4); h0 ^= (o0 ? fold(a, o0) : 0) ^ (n0 ? fold(a, n0) : 0); }
                    if (d1) { old[i + 1] = n1; const uint64_t a = fold(wkey, base + (i + 1) * 4); h1 ^= (o1 ? fold(a, o1) : 0) ^ (n1 ? fold(a, n1) : 0); }
                    if (d2) { old[i + 2] = n2; const uint64_t a = fold(wkey, base + (i + 2) * 4); h2 ^= (o2 ? fold(a, o2) : 0) ^ (n2 ? fold(a, n2) : 0); }
                    if (d3) { old[i + 3] = n3; const uint64_t a = fold(wkey, base + (i + 3) * 4); h3 ^= (o3 ? fold(a, o3) : 0) ^ (n3 ? fold(a, n3) : 0); }
                }
            }
            h ^= h0 ^ h1 ^ h2 ^ h3;
            for (; i < hi; i++) {
                const uint32_t nv = cur[i], ov = old[i];
                if (nv != ov) { old[i] = nv; const uint64_t a = fold(wkey, base + i * 4); h ^= (ov ? fold(a, ov) : 0) ^ (nv ? fold(a, nv) : 0); }
            }
        } else if (r->bytes == 8) {
            const uint64_t *cur = (const uint64_t *)mem;
            uint64_t *old = (uint64_t *)sh;
            size_t i = lo;
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= hi; i += 4) {
                const uint64_t n0 = cur[i], o0 = old[i];
                const uint64_t n1 = cur[i + 1], o1 = old[i + 1];
                const uint64_t n2 = cur[i + 2], o2 = old[i + 2];
                const uint64_t n3 = cur[i + 3], o3 = old[i + 3];
                const uint64_t d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;
                if (!(d0 | d1 | d2 | d3)) continue;
                if (d0 && d1 && d2 && d3) {
                    old[i] = n0; old[i + 1] = n1; old[i + 2] = n2; old[i + 3] = n3;
                    const uint64_t a0 = fold(wkey, base + i * 8);
                    const uint64_t a1 = fold(wkey, base + (i + 1) * 8);
                    const uint64_t a2 = fold(wkey, base + (i + 2) * 8);
                    const uint64_t a3 = fold(wkey, base + (i + 3) * 8);
                    h0 ^= (fold(a0, o0) & (0 - (uint64_t)(o0 != 0))) ^ (fold(a0, n0) & (0 - (uint64_t)(n0 != 0)));
                    h1 ^= (fold(a1, o1) & (0 - (uint64_t)(o1 != 0))) ^ (fold(a1, n1) & (0 - (uint64_t)(n1 != 0)));
                    h2 ^= (fold(a2, o2) & (0 - (uint64_t)(o2 != 0))) ^ (fold(a2, n2) & (0 - (uint64_t)(n2 != 0)));
                    h3 ^= (fold(a3, o3) & (0 - (uint64_t)(o3 != 0))) ^ (fold(a3, n3) & (0 - (uint64_t)(n3 != 0)));
                } else {
                    if (d0) { old[i] = n0; const uint64_t a = fold(wkey, base + i * 8); h0 ^= (o0 ? fold(a, o0) : 0) ^ (n0 ? fold(a, n0) : 0); }
                    if (d1) { old[i + 1] = n1; const uint64_t a = fold(wkey, base + (i + 1) * 8); h1 ^= (o1 ? fold(a, o1) : 0) ^ (n1 ? fold(a, n1) : 0); }
                    if (d2) { old[i + 2] = n2; const uint64_t a = fold(wkey, base + (i + 2) * 8); h2 ^= (o2 ? fold(a, o2) : 0) ^ (n2 ? fold(a, n2) : 0); }
                    if (d3) { old[i + 3] = n3; const uint64_t a = fold(wkey, base + (i + 3) * 8); h3 ^= (o3 ? fold(a, o3) : 0) ^ (n3 ? fold(a, n3) : 0); }
                }
            }
            h ^= h0 ^ h1 ^ h2 ^ h3;
            for (; i < hi; i++) {
                const uint64_t nv = cur[i], ov = old[i];
                if (nv != ov) { old[i] = nv; const uint64_t a = fold(wkey, base + i * 8); h ^= (ov ? fold(a, ov) : 0) ^ (nv ? fold(a, nv) : 0); }
            }
        } else if (r->bytes == 2) {
            const uint16_t *cur = (const uint16_t *)mem;
            uint16_t *old = (uint16_t *)sh;
            for (size_t i = lo; i < hi; i++) {
                const uint16_t nv = cur[i], ov = old[i];
                if (nv != ov) { old[i] = nv; const uint64_t a = fold(wkey, base + i * 2); h ^= (ov ? fold(a, ov) : 0) ^ (nv ? fold(a, nv) : 0); }
            }
        } else {
            const uint8_t *cur = (const uint8_t *)mem;
            uint8_t *old = (uint8_t *)sh;
            for (size_t i = lo; i < hi; i++) {
                const uint8_t nv = cur[i], ov = old[i];
                if (nv != ov) { old[i] = nv; const uint64_t a = fold(wkey, base + i); h ^= (ov ? fold(a, ov) : 0) ^ (nv ? fold(a, nv) : 0); }
            }
        }
        r->dirty = 0;
        r->dirty_lo = r->cells;
        r->dirty_hi = 0;
    }
    w->stand = h;
    w->dirty = 0;
}

// the same, kept as the laws change it: the nest's root and what every world came to
static uint64_t standing(void) {
    uint64_t h = M.nest ? glean_nest_settle(M.nest) : 0;
    for (size_t k = 0; k < nworlds; k++) {
        if (worlds[k].dirty) flush_world(&worlds[k]);
        h ^= worlds[k].stand;
    }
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
static inline uint64_t load_cell(const Reg *r, size_t idx) {
    const unsigned char *base = r->world->mem + r->off;
    switch (r->bytes << 1 | r->sign) {
    case 2: return ((const uint8_t *)base)[idx];
    case 3: return (uint64_t)(int64_t)((const int8_t *)base)[idx];
    case 4: return ((const uint16_t *)base)[idx];
    case 5: return (uint64_t)(int64_t)((const int16_t *)base)[idx];
    case 8: return ((const uint32_t *)base)[idx];
    case 9: return (uint64_t)(int64_t)((const int32_t *)base)[idx];
    default: return ((const uint64_t *)base)[idx];
    }
}
static inline void store_cell(Reg *r, size_t idx, uint64_t v) {
    unsigned char *base = r->world->mem + r->off;
    switch (r->bytes) {
    case 1: ((uint8_t *)base)[idx] = (uint8_t)v; break;
    case 2: ((uint16_t *)base)[idx] = (uint16_t)v; break;
    case 4: ((uint32_t *)base)[idx] = (uint32_t)v; break;
    default: ((uint64_t *)base)[idx] = v; break;
    }
    mark_dirty(r, idx);
}
static _Noreturn void past(const Reg *r, uint64_t i, uint64_t n) { stop("%s: %s[%" PRId64 "] is past the %" PRIu64 " that are %s", M.law, r->name, (int64_t)i, n, r->lent ? "borrowed" : "laid"); }
static _Noreturn void nothing(void) { stop("%s: a number is divided by nothing", M.law); }

static inline uint64_t conv(int t, uint64_t v) { return t == I32 ? (uint64_t)(int64_t)(int32_t)v : t == U32 ? (uint32_t)v : v; }
static inline int same(int ta, uint64_t a, int tb, uint64_t b) { const int t = ta > tb ? ta : tb; return conv(t, a) == conv(t, b); }
#define I(x) ((uint64_t)(int64_t)(int32_t)(x))
#define U(x) ((uint64_t)(uint32_t)(x))

// zero-division exact Euclidean quotient & remainder for positive constant divisor m > 0
static inline int64_t ediv_const(int64_t a, int64_t m, uint64_t mu, int shift, int64_t *rem_out) {
    if (shift >= 0) {
        const uint64_t mask = (UINT64_C(1) << shift) - 1u;
        const int64_t r = (int64_t)((uint64_t)a & mask);
        *rem_out = r;
        const uint64_t diff = (uint64_t)a - (uint64_t)r;
        return (int64_t)(a < 0 ? ~((~diff) >> shift) : (diff >> shift));
    }
    if (m == 1) { *rem_out = 0; return a; }
    const uint64_t um = (uint64_t)m;
    if (a >= 0) {
        const uint64_t ua = (uint64_t)a;
        uint64_t q = (uint64_t)(((unsigned __int128)ua * mu) >> 64);
        uint64_t r = ua - q * um;
        if (r >= um) { r -= um; q++; }
        *rem_out = (int64_t)r;
        return (int64_t)q;
    }
    const uint64_t ua = 0 - (uint64_t)a;
    uint64_t q = (uint64_t)(((unsigned __int128)ua * mu) >> 64);
    uint64_t r = ua - q * um;
    if (r >= um) { r -= um; q++; }
    if (r == 0) { *rem_out = 0; return (int64_t)(0 - q); }
    *rem_out = (int64_t)(um - r);
    return (int64_t)(0 - q - 1u);
}

static int find_word(const char *name, size_t argc, void **fn_out) {
    if (argc == 1) {
        if (!strcmp(name, "sqrtq")) { *fn_out = (void *)glean_sqrtq; return 1; }
        if (!strcmp(name, "log2q")) { *fn_out = (void *)glean_log2q; return 1; }
        if (!strcmp(name, "sqrtd")) { *fn_out = (void *)glean_sqrtd; return 1; }
        if (!strcmp(name, "ftod"))  { *fn_out = (void *)glean_ftod;  return 1; }
        if (!strcmp(name, "dtof"))  { *fn_out = (void *)glean_dtof;  return 1; }
        if (!strcmp(name, "itof"))  { *fn_out = (void *)glean_itof;  return 1; }
        if (!strcmp(name, "ltof"))  { *fn_out = (void *)glean_ltof;  return 1; }
        if (!strcmp(name, "itod"))  { *fn_out = (void *)glean_itod;  return 1; }
        if (!strcmp(name, "ltod"))  { *fn_out = (void *)glean_ltod;  return 1; }
        if (!strcmp(name, "ftoi"))  { *fn_out = (void *)glean_ftoi;  return 1; }
        if (!strcmp(name, "ftol"))  { *fn_out = (void *)glean_ftol;  return 1; }
        if (!strcmp(name, "dtoi"))  { *fn_out = (void *)glean_dtoi;  return 1; }
        if (!strcmp(name, "dtol"))  { *fn_out = (void *)glean_dtol;  return 1; }
        return 0;
    }
    if (argc == 2) {
        if (!strcmp(name, "mulq")) { *fn_out = (void *)glean_mulq; return 1; }
        if (!strcmp(name, "divq")) { *fn_out = (void *)glean_divq; return 1; }
        if (!strcmp(name, "hypq")) { *fn_out = (void *)glean_hypq; return 1; }
        if (!strcmp(name, "rootq")) { *fn_out = (void *)glean_rootq; return 1; }
        if (!strcmp(name, "addf")) { *fn_out = (void *)glean_addf; return 1; }
        if (!strcmp(name, "subf")) { *fn_out = (void *)glean_subf; return 1; }
        if (!strcmp(name, "mulf")) { *fn_out = (void *)glean_mulf; return 1; }
        if (!strcmp(name, "divf")) { *fn_out = (void *)glean_divf; return 1; }
        if (!strcmp(name, "remf")) { *fn_out = (void *)glean_remf; return 1; }
        if (!strcmp(name, "cmpf")) { *fn_out = (void *)glean_cmpf; return 1; }
        if (!strcmp(name, "addd")) { *fn_out = (void *)glean_addd; return 1; }
        if (!strcmp(name, "subd")) { *fn_out = (void *)glean_subd; return 1; }
        if (!strcmp(name, "muld")) { *fn_out = (void *)glean_muld; return 1; }
        if (!strcmp(name, "divd")) { *fn_out = (void *)glean_divd; return 1; }
        if (!strcmp(name, "remd")) { *fn_out = (void *)glean_remd; return 1; }
        if (!strcmp(name, "cmpd")) { *fn_out = (void *)glean_cmpd; return 1; }
        if (!strcmp(name, "addl")) { *fn_out = (void *)glean_addl; return 1; }
        if (!strcmp(name, "subl")) { *fn_out = (void *)glean_subl; return 1; }
        if (!strcmp(name, "mull")) { *fn_out = (void *)glean_mull; return 1; }
        if (!strcmp(name, "shll")) { *fn_out = (void *)glean_shll; return 1; }
        if (!strcmp(name, "shrl")) { *fn_out = (void *)glean_shrl; return 1; }
        return 0;
    }
    if (argc == 3) {
        if (!strcmp(name, "fmaf")) { *fn_out = (void *)glean_fmaf; return 1; }
        if (!strcmp(name, "fmad")) { *fn_out = (void *)glean_fmad; return 1; }
    }
    return 0;
}

static int is_binop(const char *f) {
    if (!f[0]) return 0;
    if (!f[1]) {
        const char c = f[0];
        return c == '*' || c == '/' || c == '%' || c == '+' || c == '-' || c == '<' || c == '>' || c == '&' || c == '^' || c == '|';
    }
    if (!f[2]) {
        return !strcmp(f, "<<") || !strcmp(f, ">>") || !strcmp(f, "<=") || !strcmp(f, ">=") ||
               !strcmp(f, "==") || !strcmp(f, "!=") || !strcmp(f, "&&") || !strcmp(f, "||");
    }
    return 0;
}

// ---------------------------------------------------------------- IR construction & exact algebraic simplification

typedef struct { const char *name; int slot, t, is_u31; const Node *is; } Name;
typedef struct { Reg *r; int wire, wires; } Lent;
typedef struct { World *world; const char *law; Name name[256]; int names, floor; Lent lent[32]; int lents; int slots, top; } Ctx;

static _Noreturn void refuse(const Ctx *c, const char *f, ...) {
    char why[400]; va_list a; va_start(a, f); vsnprintf(why, sizeof why, f, a); va_end(a);
    die("%s: %s", c->law, why); exit(1);
}
static Node *node(int kind, int t) { Node *n = vm_alloc(sizeof *n); n->kind = kind; n->t = t; return n; }
static const Node *num(int t, uint64_t k) { Node *n = node(NK_NUM, t); n->k = k; n->is_u31 = (k <= 0x7fffffffULL); return n; }
static int counted(const Node *n) { return n->kind == NK_NUM; }

static int is_pure(const Node *n) {
    if (!n) return 1;
    switch (n->kind) {
    case NK_NUM: case NK_VAR: return 1;
    case NK_I32: case NK_U32: case NK_NOT: case NK_NEG_W: case NK_NEG_I: case NK_NEG_U: case NK_INV_W: case NK_INV_U:
        return is_pure(n->a);
    case NK_ADD_W: case NK_ADD_I: case NK_ADD_U:
    case NK_SUB_W: case NK_SUB_I: case NK_SUB_U:
    case NK_MUL_W: case NK_MUL_I: case NK_MUL_U:
    case NK_BAND: case NK_BXOR: case NK_BOR:
    case NK_SHL_I: case NK_SHL_U: case NK_SHL_W:
    case NK_SHR_I: case NK_SHR_U: case NK_SHR_L: case NK_SHR_W:
    case NK_LT_S: case NK_LT_U: case NK_LE_S: case NK_LE_U:
    case NK_GT_S: case NK_GT_U: case NK_GE_S: case NK_GE_U:
    case NK_EQ: case NK_NE: case NK_AND: case NK_OR:
        return is_pure(n->a) && is_pure(n->b);
    case NK_IF:
        return is_pure(n->a) && is_pure(n->b) && is_pure(n->c);
    default:
        return 0;
    }
}

static uint64_t eval_const_node(const Node *n) {
    const uint64_t a = n->a ? n->a->k : 0, b = n->b ? n->b->k : 0;
    switch (n->kind) {
    case NK_NUM: return n->k;
    case NK_I32: return I(a); case NK_U32: return U(a);
    case NK_ADD_W: return a + b; case NK_ADD_I: return I(a + b); case NK_ADD_U: return U(a + b);
    case NK_SUB_W: return a - b; case NK_SUB_I: return I(a - b); case NK_SUB_U: return U(a - b);
    case NK_MUL_W: return a * b; case NK_MUL_I: return I(a * b); case NK_MUL_U: return U(a * b);
    case NK_BAND: return a & b; case NK_BXOR: return a ^ b; case NK_BOR: return a | b;
    case NK_SHL_I: return I((uint32_t)a << (b & 31)); case NK_SHL_U: return U((uint32_t)a << (b & 31)); case NK_SHL_W: return a << (b & 63);
    case NK_SHR_I: return I((int32_t)a >> (b & 31)); case NK_SHR_U: return U((uint32_t)a >> (b & 31));
    case NK_SHR_L: return (uint64_t)((int64_t)a >> (b & 63)); case NK_SHR_W: return a >> (b & 63);
    case NK_LT_S: return (uint64_t)((int64_t)a < (int64_t)b); case NK_LT_U: return (uint64_t)(a < b);
    case NK_LE_S: return (uint64_t)((int64_t)a <= (int64_t)b); case NK_LE_U: return (uint64_t)(a <= b);
    case NK_GT_S: return (uint64_t)((int64_t)a > (int64_t)b); case NK_GT_U: return (uint64_t)(a > b);
    case NK_GE_S: return (uint64_t)((int64_t)a >= (int64_t)b); case NK_GE_U: return (uint64_t)(a >= b);
    case NK_EQ: return (uint64_t)(a == b); case NK_NE: return (uint64_t)(a != b);
    case NK_AND: return (uint64_t)(a && b); case NK_OR: return (uint64_t)(a || b); case NK_NOT: return (uint64_t)(!a);
    case NK_NEG_W: return 0 - a; case NK_NEG_I: return I(0 - a); case NK_NEG_U: return U(0 - a);
    case NK_INV_W: return ~a; case NK_INV_U: return (uint32_t)~a;
    default: return 0;
    }
}

static const Node *settled(Node *n) {             // what is made of numbers alone is a number
    if ((n->a && !counted(n->a)) || (n->b && !counted(n->b)) || (n->c && !counted(n->c))) return n;
    n->k = eval_const_node(n);
    n->kind = NK_NUM; n->a = n->b = n->c = NULL;
    n->is_u31 = (n->k <= 0x7fffffffULL);
    return n;
}

static const Node *to(int t, const Node *a) {
    if (a->t == t) return a;
    if (t >= I64) { Node *n = vm_alloc(sizeof *n); *n = *a; n->t = t; return n; }
    Node *n = node(t == I32 ? NK_I32 : NK_U32, t); n->a = a;
    if (a->is_u31) n->is_u31 = 1;
    return settled(n);
}

static const Node *two(const Ctx *c, const char *op, const Node *a, const Node *b) {
    const int shift = !strcmp(op, "<<") || !strcmp(op, ">>"), t = shift ? a->t : a->t > b->t ? a->t : b->t;
    Node *n = node(NK_NUM, t);
    if (!strcmp(op, "&&") || !strcmp(op, "||")) {
        n->kind = op[0] == '&' ? NK_AND : NK_OR; n->t = I32; n->is_u31 = 1; n->a = a; n->b = b;
        if (counted(a)) {
            if (n->kind == NK_AND && !a->k) return num(I32, 0);
            if (n->kind == NK_OR && a->k) return num(I32, 1);
        }
        return settled(n);
    }
    n->a = shift ? a : to(t, a); n->b = shift ? b : to(t, b);
    if (!strcmp(op, "+")) n->kind = t == I32 ? NK_ADD_I : t == U32 ? NK_ADD_U : NK_ADD_W;
    else if (!strcmp(op, "-")) n->kind = t == I32 ? NK_SUB_I : t == U32 ? NK_SUB_U : NK_SUB_W;
    else if (!strcmp(op, "*")) n->kind = t == I32 ? NK_MUL_I : t == U32 ? NK_MUL_U : NK_MUL_W;
    else if (!strcmp(op, "/")) { n->kind = t == I32 ? NK_DIV_I : t == U32 ? NK_DIV_U : t == I64 ? NK_DIV_L : NK_DIV_W; return n; }
    else if (!strcmp(op, "%")) { n->kind = t == I32 ? NK_MOD_I : t == U32 ? NK_MOD_U : t == I64 ? NK_MOD_L : NK_MOD_W; return n; }
    else if (!strcmp(op, "<<")) n->kind = t == I32 ? NK_SHL_I : t == U32 ? NK_SHL_U : NK_SHL_W;
    else if (!strcmp(op, ">>")) n->kind = t == I32 ? NK_SHR_I : t == U32 ? NK_SHR_U : t == I64 ? NK_SHR_L : NK_SHR_W;
    else if (!strcmp(op, "&")) { n->kind = NK_BAND; n->is_u31 = (n->a->is_u31 || n->b->is_u31); }
    else if (!strcmp(op, "^")) n->kind = NK_BXOR;
    else if (!strcmp(op, "|")) n->kind = NK_BOR;
    else {
        const int sign = t == I32 || t == I64; n->t = I32; n->is_u31 = 1;
        if (!strcmp(op, "<")) n->kind = sign ? NK_LT_S : NK_LT_U; else if (!strcmp(op, "<=")) n->kind = sign ? NK_LE_S : NK_LE_U;
        else if (!strcmp(op, ">")) n->kind = sign ? NK_GT_S : NK_GT_U; else if (!strcmp(op, ">=")) n->kind = sign ? NK_GE_S : NK_GE_U;
        else if (!strcmp(op, "==")) n->kind = NK_EQ; else if (!strcmp(op, "!=")) n->kind = NK_NE;
        else refuse(c, "%s is not a word of glean", op);
    }
    if (counted(n->a) && counted(n->b)) return settled(n);
    // Sound 2's-complement algebraic & non-negative-31-bit simplifications (pure operands only)
    const Node *na = n->a, *nb = n->b;
    switch (n->kind) {
    case NK_BAND:
        if (counted(nb) && nb->k == 0 && is_pure(na)) return num(n->t, 0);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        if (counted(nb) && nb->k == 0xffffffffULL && na->is_u31) return to(n->t, na);
        if (counted(na) && na->k == 0xffffffffULL && nb->is_u31) return to(n->t, nb);
        break;
    case NK_SHR_L: case NK_SHR_W:
        if (counted(nb) && (nb->k & 63u) == 0) return to(n->t, na);
        if (counted(nb) && (nb->k & 63u) >= 32u && na->is_u31 && is_pure(na)) return num(n->t, 0);
        if (na->is_u31) n->is_u31 = 1;
        break;
    case NK_SHL_W:
        if (counted(nb) && (nb->k & 63u) == 0) return to(n->t, na);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        break;
    case NK_SHL_I: case NK_SHL_U:
        if (counted(nb) && (nb->k & 31u) == 0) return to(n->t, na);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        break;
    case NK_MUL_W: case NK_MUL_I: case NK_MUL_U:
        if (counted(nb) && nb->k == 0 && is_pure(na)) return num(n->t, 0);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        if (counted(nb) && nb->k == 1) return na;
        if (counted(na) && na->k == 1) return nb;
        break;
    case NK_ADD_W: case NK_ADD_I: case NK_ADD_U:
        if (counted(nb) && nb->k == 0) return na;
        if (counted(na) && na->k == 0) return nb;
        break;
    case NK_SUB_W: case NK_SUB_I: case NK_SUB_U:
        if (counted(nb) && nb->k == 0) return na;
        break;
    case NK_BOR: case NK_BXOR:
        if (counted(nb) && nb->k == 0) return na;
        if (counted(na) && na->k == 0) return nb;
        break;
    default: break;
    }
    return n;
}

static Reg *reg_of(const Ctx *c, const char *name) {
    for (size_t i = 0; c->world && i < c->world->regs; i++) if (!strcmp(c->world->reg[i].name, name)) return &c->world->reg[i];
    refuse(c, "%s is not a register that is written here", name);
}
static const Node *ex(Ctx *c, const J *j);
static int slot(Ctx *c, int n) { const int at = c->slots; c->slots += n; if (c->slots > c->top) c->top = c->slots; return at; }
static const Node **exs(Ctx *c, const J *l) {
    const Node **v = vm_alloc(sizeof *v * (l->len + 1));
    for (size_t i = 0; i < l->len; i++) v[i] = ex(c, l->v[i]);
    return v;
}
static VmProg *compile_expr_prog(const Node *root, int base_slots);
static const Node *fn_body(Fn *f) {
    if (!f->made) {
        f->made = 1;
        Ctx *c = vm_alloc(sizeof *c);
        c->world = f->world; c->law = f->name;
        if (f->args->len > 16) refuse(c, "a fn takes sixteen numbers and no more");
        for (size_t i = 0; i < f->args->len; i++) c->name[c->names++] = (Name){f->args->v[i]->s, (int)i, I64, 0, NULL};
        c->slots = c->top = (int)f->args->len;
        f->n = (int)f->args->len;
        f->body = to(I64, ex(c, f->text));
        f->slots = c->top;
        f->prog = compile_expr_prog(f->body, f->slots);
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
            Node *n = node(NK_VAR, c->name[i].t); n->slot = c->name[i].slot; n->is_u31 = c->name[i].is_u31; return n;
        }
        refuse(c, "%s is not named here", j->v[1]->s);
    }
    if (kind[0] == 'a') {
        Reg *r = reg_of(c, j->v[1]->s); const J *ix = j->v[2];
        Node *n = node(NK_LAID, r->t); n->r = r; n->ix = exs(c, ix); n->n = (int)ix->len;
        if (r->lent) {
            int k = c->lents; while (k-- > 0 && c->lent[k].r != r) {}
            if (k < 0 || ix->len != 1) refuse(c, "%s is lent, and here it is used without being borrowed", r->name);
            n->kind = NK_WIRE; n->wire = c->lent[k].wire; n->wires = c->lent[k].wires;
        } else if (r->nest) { if (ix->len != 1) refuse(c, "%s is of the nest and has one address", r->name); n->kind = NK_NEST; }
        else { if ((int)ix->len != r->dims) refuse(c, "%s has %d places and is given %zu", r->name, r->dims, ix->len); n->kind = r->dims == 1 ? NK_LAID1 : NK_LAID; }
        return n;
    }
    const char *f = j->v[1]->s; const J *l = j->v[2];
    const int word = (l->len == 1 && (!strcmp(f, "-") || !strcmp(f, "!") || !strcmp(f, "~"))) || (l->len == 3 && !strcmp(f, "?")) || (l->len == 2 && is_binop(f));
    Fn *fn = NULL;
    for (size_t i = 0; !word && c->world && i < c->world->fns; i++) if (!strcmp(c->world->fn[i].name, f)) fn = &c->world->fn[i];
    if (fn && !fn->making) {                     // a fn is said where it is asked. what it is given is worked out once, and a name or a number is read where it stands
        if (fn->args->len != l->len) refuse(c, "%s takes %zu numbers and is given %zu", f, fn->args->len, l->len);
        if (c->names + (int)l->len > 250) refuse(c, "too many names are in use at once");
        const int names = c->names, floor = c->floor, slots = c->slots, first = slot(c, (int)l->len);
        Node *n = node(NK_GIVEN, I64); n->ix = vm_alloc(sizeof *n->ix * (l->len + 1)); n->into = vm_alloc(sizeof *n->into * (l->len + 1));
        Name given[16]; if (l->len > 16) refuse(c, "a fn takes sixteen numbers and no more");
        for (size_t i = 0; i < l->len; i++) {
            const Node *arg = to(I64, ex(c, l->v[i]));
            if (arg->kind == NK_VAR || arg->kind == NK_NUM) given[i] = (Name){fn->args->v[i]->s, 0, I64, arg->is_u31, arg};
            else { given[i] = (Name){fn->args->v[i]->s, first + (int)i, I64, arg->is_u31, NULL}; n->ix[n->n] = arg; n->into[n->n++] = first + (int)i; }
        }
        c->floor = c->names; for (size_t i = 0; i < l->len; i++) c->name[c->names++] = given[i];
        fn->making = 1; n->a = to(I64, ex(c, fn->text)); fn->making = 0;
        c->names = names; c->floor = floor; c->slots = slots;
        return n->n ? n : n->a;
    }
    const Node **v = exs(c, l);
    if (l->len == 1 && (!strcmp(f, "-") || !strcmp(f, "!") || !strcmp(f, "~"))) {
        Node *n = node(NK_NOT, v[0]->t); n->a = v[0];
        if (f[0] == '!') { n->kind = NK_NOT; n->t = I32; n->is_u31 = 1; }
        else if (f[0] == '-') n->kind = n->t == I32 ? NK_NEG_I : n->t == U32 ? NK_NEG_U : NK_NEG_W;
        else n->kind = n->t == U32 ? NK_INV_U : NK_INV_W;
        return settled(n);
    }
    if (l->len == 3 && !strcmp(f, "?")) {
        const int t = v[1]->t > v[2]->t ? v[1]->t : v[2]->t;
        Node *n = node(NK_IF, t); n->a = v[0]; n->b = to(t, v[1]); n->c = to(t, v[2]);
        n->is_u31 = (n->b->is_u31 && n->c->is_u31);
        return counted(v[0]) ? (v[0]->k ? n->b : n->c) : n;
    }
    if (l->len == 2 && is_binop(f)) return two(c, f, v[0], v[1]);
    void *wfn = NULL;
    if (!fn && find_word(f, l->len, &wfn)) {
        Node *n = node(l->len == 1 ? NK_WORD1 : l->len == 2 ? NK_WORD2 : NK_WORD3, I64); n->call = wfn;
        n->a = to(I64, v[0]); if (l->len > 1) n->b = to(I64, v[1]); if (l->len > 2) n->c = to(I64, v[2]);
        return n;
    }
    if (!fn) refuse(c, "%s is not written in glean. say it under fns", f);
    if (fn->args->len != l->len) refuse(c, "%s takes %zu numbers and is given %zu", f, fn->args->len, l->len);
    fn_body(fn);                                 // a fn that asks itself is asked as a call, with a frame of its own
    Node *n = node(NK_CALL, I64); n->fn = fn; n->n = (int)l->len; n->ix = v;
    for (size_t i = 0; i < l->len; i++) v[i] = to(I64, v[i]);
    return n;
}

static void wires(const Ctx *c, const Reg *r, int *wire, int *n) {
    *wire = *n = 0;
    if (!r->lent) return;
    int k = c->lents; while (k-- > 0 && c->lent[k].r != r) {}
    if (k < 0) refuse(c, "%s is lent, and here it is used without being borrowed", r->name);
    *wire = c->lent[k].wire; *n = c->lent[k].wires;
}
static const Step *st(Ctx *c, const J *j) {
    const char *kind = j->v[0]->s; Step *s = vm_alloc(sizeof *s);
    if (!strcmp(kind, "skip")) { s->kind = SK_SKIP; return s; }
    if (!strcmp(kind, "seq")) {
        s->kind = SK_SEQ; s->n = (int)j->len - 1; s->s = vm_alloc(sizeof *s->s * j->len);
        for (int i = 0; i < s->n; i++) s->s[i] = st(c, j->v[i + 1]);
        return s->n == 1 ? s->s[0] : s;
    }
    if (!strcmp(kind, "act")) {
        const char *o = j->v[1]->s;
        s->kind = SK_ACT; s->act = !strcmp(o, "add") ? ADD : !strcmp(o, "sub") ? SUB : !strcmp(o, "flip") ? FLIP : TURN;
        s->r = reg_of(c, j->v[2]->s); s->ix = exs(c, j->v[3]); s->a = ex(c, j->v[4]); wires(c, s->r, &s->wire, &s->wires);
        if (!s->r->lent && !s->r->nest && (int)j->v[3]->len != s->r->dims) refuse(c, "%s has %d places and is given %zu", s->r->name, s->r->dims, j->v[3]->len);
        if (s->r->own && s->r->dims == 1 && s->r->whole) s->kind = SK_ACT1;
        return s;
    }
    if (!strcmp(kind, "swap") || !strcmp(kind, "trade")) {
        const int trade = kind[0] == 't';
        s->kind = trade ? SK_TRADE : SK_SWAP;
        s->r = reg_of(c, j->v[1]->s); s->ix = exs(c, j->v[2]); wires(c, s->r, &s->wire, &s->wires);
        if (trade) { s->a = to(I64, ex(c, j->v[3])); s->b = to(I64, ex(c, j->v[6])); }
        s->q = reg_of(c, j->v[trade ? 4 : 3]->s); s->jx = exs(c, j->v[trade ? 5 : 4]); wires(c, s->q, &s->wire2, &s->wires2);
        return s;
    }
    s->s = vm_alloc(sizeof *s->s);
    if (!strcmp(kind, "when")) { s->kind = SK_WHEN; s->a = ex(c, j->v[1]); s->s[0] = st(c, j->v[2]); return s; }
    if (!strcmp(kind, "let")) {
        s->kind = SK_LET; s->a = ex(c, j->v[2]);
        const int names = c->names, slots = c->slots; s->slot = slot(c, 1);
        c->name[c->names++] = (Name){j->v[1]->s, s->slot, s->a->t, s->a->is_u31, NULL};
        s->s[0] = st(c, j->v[3]); c->names = names; c->slots = slots;
        return s;
    }
    if (!strcmp(kind, "each")) {
        s->kind = SK_EACH; s->up = j->v[1]->k == J_TRUE; s->a = ex(c, j->v[3]);
        const int names = c->names, slots = c->slots; s->slot = slot(c, 1);
        c->name[c->names++] = (Name){j->v[2]->s, s->slot, I32, 1, NULL};
        s->s[0] = st(c, j->v[4]); c->names = names; c->slots = slots;
        return s;
    }
    if (!strcmp(kind, "once")) {
        s->kind = SK_ONCE; s->out = j->v[1]->k == J_TRUE; s->r = reg_of(c, j->v[2]->s); s->ix = exs(c, j->v[3]); wires(c, s->r, &s->wire, &s->wires);
        if (!s->r->clocked) refuse(c, "%s has no clock, so it can not be struck", s->r->name);
        const int names = c->names;
        for (size_t i = 0; i < s->r->index->len && i < j->v[3]->len; i++) c->name[c->names++] = (Name){s->r->index->v[i]->s, 0, 0, s->ix[i]->is_u31, s->ix[i]};
        s->b = ex(c, s->r->clock); c->names = names;
        if (s->out) s->b = to(I64, s->b);
        s->z = s->r->before; s->tz = s->z > INT32_MIN && s->z <= INT32_MAX ? I32 : I64;
        s->a = ex(c, j->v[4]); s->s[0] = st(c, j->v[5]);
        return s;
    }
    if (!strcmp(kind, "lend")) {
        s->kind = SK_LEND; s->r = reg_of(c, j->v[1]->s); s->wires = (int)j->v[2]->i; s->strung = j->v[3]->k == J_TRUE;
        const int slots = c->slots; s->wire = slot(c, s->wires);
        if (c->lents == 32) refuse(c, "thirty-two wires are borrowed at once and no more");
        c->lent[c->lents++] = (Lent){s->r, s->wire, s->wires};
        s->s[0] = st(c, j->v[4]); c->lents--; c->slots = slots;
        return s;
    }
    refuse(c, "%s is asked of a look, and a look is not written in glean. write what it finds as a law", j->v[1]->s);
}

// ---------------------------------------------------------------- flat L1i-resident register bytecode VM

enum VmOpCode {
    OP_HALT = 0,
    OP_MOV, OP_MOVK, OP_I32, OP_U32,
    OP_ADD_W, OP_ADD_I, OP_ADD_U,
    OP_SUB_W, OP_SUB_I, OP_SUB_U,
    OP_MUL_W, OP_MUL_I, OP_MUL_U,
    OP_BAND, OP_BXOR, OP_BOR,
    OP_SHL_I, OP_SHL_U, OP_SHL_W,
    OP_SHR_I, OP_SHR_U, OP_SHR_L, OP_SHR_W,
    OP_LT_S, OP_LT_U, OP_LE_S, OP_LE_U,
    OP_GT_S, OP_GT_U, OP_GE_S, OP_GE_U,
    OP_EQ, OP_NE,
    OP_DIV_I, OP_DIV_U, OP_DIV_L, OP_DIV_W,
    OP_MOD_I, OP_MOD_U, OP_MOD_L, OP_MOD_W,
    OP_ADD_WK, OP_ADD_IK, OP_ADD_UK,
    OP_SUB_WK, OP_SUB_IK, OP_SUB_UK,
    OP_MUL_WK, OP_MUL_IK, OP_MUL_UK,
    OP_BAND_K, OP_BXOR_K, OP_BOR_K,
    OP_SHL_WK, OP_SHL_IK, OP_SHL_UK,
    OP_SHR_LK, OP_SHR_WK, OP_SHR_IK, OP_SHR_UK,
    OP_LT_SK, OP_LT_UK, OP_LE_SK, OP_GT_SK, OP_GE_SK, OP_EQ_K, OP_NE_K,
    OP_NOT, OP_BOOL, OP_NEG_W, OP_NEG_I, OP_NEG_U, OP_INV_W, OP_INV_U,
    OP_JMP, OP_JZ, OP_JNZ,
    OP_FOR_UP_INIT, OP_FOR_UP_NEXT, OP_FOR_DN_INIT, OP_FOR_DN_NEXT,
    OP_LD1_U32, OP_LD1_I32, OP_LD1_U64, OP_LD1_I64, OP_LD1_GEN,
    OP_LD2_I32, OP_LD2_64, OP_LD_GEN, OP_LD_NEST, OP_LD_WIRE,
    OP_ACT1_U32, OP_ACT1_I32, OP_ACT1_64, OP_ACT1_GEN,
    OP_ACT2_I32, OP_ACT2_64, OP_ACT_NEST, OP_ACT_GEN,
    OP_SWAP, OP_TRADE_1D_CONST, OP_TRADE_2D_CONST, OP_TRADE_GEN,
    OP_ONCE_OUT_CHK, OP_ONCE_SET, OP_ONCE_IN_CHK, OP_ONCE_IN_ELSE,
    OP_ASK_NZ, OP_ASK_Z, OP_ASK_TRUE,
    OP_LEND_ZERO, OP_LEND_CHECK,
    OP_WORD1, OP_WORD2, OP_WORD3, OP_CALL_FN,
    OP_VEC_RR, OP_VEC_LCG, OP_VEC_STENCIL3_I32, OP_CHECK_BOUND,
    OP_XSHR_L, OP_XSHRMUL_L,
    OP_COUNT
};

typedef struct {
    uint8_t op, aux;
    uint16_t dst, src1, src2;
    union { uint64_t imm; int64_t simm; Reg *reg; void *ptr; } u;
} VmOp;
_Static_assert(sizeof(VmOp) == 16, "VmOp must stay 16 bytes for L1i density");

struct VmProg { VmOp *ops; size_t len; int max_regs; };

typedef struct { Reg *r; uint16_t ix[8]; int dims, wire, wires; } PlaceDesc;
typedef struct { PlaceDesc p; int act; uint16_t val_reg; } ActGenDesc;
typedef struct { PlaceDesc a, b; } SwapDesc;
typedef struct {
    Reg *r, *q; int64_t m, n; uint64_t mu_m, mu_n; int shift_m, shift_n;
    uint16_t rx0, rx1, qx0, qx1;
} TradeConstDesc;
typedef struct { PlaceDesc a, b; uint16_t m_reg, n_reg; } TradeGenDesc;
typedef struct { PlaceDesc p; uint16_t now_reg, is_reg; int tz; int64_t z; int64_t jump_off, else_jump_off; } OnceDesc;
typedef struct { uint64_t mul, mask; uint32_t sh; } XshrMulDesc;
typedef struct { Fn *fn; uint16_t argc, args[16]; } CallDesc;
typedef struct { void *fn; uint16_t a, b, c; } Word3Desc;
typedef struct { Reg *dst, *src; int act, up; } VecRRDesc;
typedef struct { Reg *dst; uint64_t A, B, M1, C, M2, sh_k, sh_mask; uint16_t sh_slot; int sh_is_const, act, up; } VecLcgDesc;
typedef struct { Reg *dst, *src; uint32_t sh; int act, up; } VecStencil3Desc;

typedef struct {
    VmOp *ops; size_t len, cap;
    int next_reg, max_regs;
} Builder;

static uint16_t alloc_reg(Builder *b) {
    int r = b->next_reg++;
    if (b->next_reg > b->max_regs) b->max_regs = b->next_reg;
    if (r >= 65530) die("vm register limit exceeded");
    return (uint16_t)r;
}

static size_t emit(Builder *b, VmOp op) {
    if (b->len == b->cap) {
        size_t ncap = b->cap ? b->cap * 2u : 64u;
        VmOp *nops = vm_alloc(ncap * sizeof *nops);
        if (b->len) memcpy(nops, b->ops, b->len * sizeof *nops);
        b->ops = nops; b->cap = ncap;
    }
    b->ops[b->len] = op;
    return b->len++;
}

static void patch_jmp(Builder *b, size_t at, size_t target) {
    b->ops[at].u.simm = (int64_t)target - (int64_t)(at + 1);
}

static int node_uses_slot(const Node *n, int slot_id) {
    if (!n) return 0;
    if (n->kind == NK_VAR && n->slot == slot_id) return 1;
    if (node_uses_slot(n->a, slot_id) || node_uses_slot(n->b, slot_id) || node_uses_slot(n->c, slot_id)) return 1;
    for (int i = 0; i < n->n; i++) if (n->ix && node_uses_slot(n->ix[i], slot_id)) return 1;
    return 0;
}

static uint16_t compile_expr(Builder *b, const Node *n, int force_dst);

static uint16_t compile_expr_into(Builder *b, const Node *n, uint16_t dst) {
    uint16_t r = compile_expr(b, n, (int)dst);
    if (r != dst) emit(b, (VmOp){.op = OP_MOV, .dst = dst, .src1 = r});
    return dst;
}

static void compile_place(Builder *b, Reg *r, const Node *const *ix, int wire, int wires_n, PlaceDesc *pd) {
    pd->r = r; pd->wire = wire; pd->wires = wires_n;
    pd->dims = (r->lent || r->nest) ? 1 : r->dims;
    for (int d = 0; d < pd->dims; d++) {
        uint16_t reg = compile_expr(b, ix[d], -1);
        if (reg < (uint16_t)b->next_reg) pd->ix[d] = reg;
        else { uint16_t t = alloc_reg(b); emit(b, (VmOp){.op = OP_MOV, .dst = t, .src1 = reg}); pd->ix[d] = t; }
    }
}

static int imm_op_for(int nk) {
    switch (nk) {
    case NK_ADD_W: return OP_ADD_WK; case NK_ADD_I: return OP_ADD_IK; case NK_ADD_U: return OP_ADD_UK;
    case NK_SUB_W: return OP_SUB_WK; case NK_SUB_I: return OP_SUB_IK; case NK_SUB_U: return OP_SUB_UK;
    case NK_MUL_W: return OP_MUL_WK; case NK_MUL_I: return OP_MUL_IK; case NK_MUL_U: return OP_MUL_UK;
    case NK_BAND: return OP_BAND_K; case NK_BXOR: return OP_BXOR_K; case NK_BOR: return OP_BOR_K;
    case NK_SHL_W: return OP_SHL_WK; case NK_SHL_I: return OP_SHL_IK; case NK_SHL_U: return OP_SHL_UK;
    case NK_SHR_L: return OP_SHR_LK; case NK_SHR_W: return OP_SHR_WK; case NK_SHR_I: return OP_SHR_IK; case NK_SHR_U: return OP_SHR_UK;
    case NK_LT_S: return OP_LT_SK; case NK_LT_U: return OP_LT_UK; case NK_LE_S: return OP_LE_SK;
    case NK_GT_S: return OP_GT_SK; case NK_GE_S: return OP_GE_SK; case NK_EQ: return OP_EQ_K; case NK_NE: return OP_NE_K;
    default: return -1;
    }
}

static uint8_t reg_op_for(int nk) {
    switch (nk) {
    case NK_ADD_W: return OP_ADD_W; case NK_ADD_I: return OP_ADD_I; case NK_ADD_U: return OP_ADD_U;
    case NK_SUB_W: return OP_SUB_W; case NK_SUB_I: return OP_SUB_I; case NK_SUB_U: return OP_SUB_U;
    case NK_MUL_W: return OP_MUL_W; case NK_MUL_I: return OP_MUL_I; case NK_MUL_U: return OP_MUL_U;
    case NK_BAND: return OP_BAND; case NK_BXOR: return OP_BXOR; case NK_BOR: return OP_BOR;
    case NK_SHL_I: return OP_SHL_I; case NK_SHL_U: return OP_SHL_U; case NK_SHL_W: return OP_SHL_W;
    case NK_SHR_I: return OP_SHR_I; case NK_SHR_U: return OP_SHR_U; case NK_SHR_L: return OP_SHR_L; case NK_SHR_W: return OP_SHR_W;
    case NK_LT_S: return OP_LT_S; case NK_LT_U: return OP_LT_U; case NK_LE_S: return OP_LE_S; case NK_LE_U: return OP_LE_U;
    case NK_GT_S: return OP_GT_S; case NK_GT_U: return OP_GT_U; case NK_GE_S: return OP_GE_S; case NK_GE_U: return OP_GE_U;
    case NK_EQ: return OP_EQ; case NK_NE: return OP_NE;
    case NK_DIV_I: return OP_DIV_I; case NK_DIV_U: return OP_DIV_U; case NK_DIV_L: return OP_DIV_L; case NK_DIV_W: return OP_DIV_W;
    case NK_MOD_I: return OP_MOD_I; case NK_MOD_U: return OP_MOD_U; case NK_MOD_L: return OP_MOD_L; case NK_MOD_W: return OP_MOD_W;
    default: die("unknown binary node kind"); return OP_HALT;
    }
}

static uint16_t compile_expr(Builder *b, const Node *n, int force_dst) {
    if (n->kind == NK_VAR) {
        if (force_dst >= 0 && force_dst != n->slot) {
            emit(b, (VmOp){.op = OP_MOV, .dst = (uint16_t)force_dst, .src1 = (uint16_t)n->slot});
            return (uint16_t)force_dst;
        }
        return (uint16_t)n->slot;
    }
    const int saved = b->next_reg;
    const uint16_t dst = force_dst >= 0 ? (uint16_t)force_dst : alloc_reg(b);
    const int inner_base = b->next_reg;
    switch (n->kind) {
    case NK_NUM:
        emit(b, (VmOp){.op = OP_MOVK, .dst = dst, .u.imm = n->k});
        break;
    case NK_I32: case NK_U32: case NK_NOT: case NK_NEG_W: case NK_NEG_I: case NK_NEG_U: case NK_INV_W: case NK_INV_U: {
        const uint16_t a = compile_expr(b, n->a, -1);
        const uint8_t op = n->kind == NK_I32 ? OP_I32 : n->kind == NK_U32 ? OP_U32 : n->kind == NK_NOT ? OP_NOT :
                           n->kind == NK_NEG_W ? OP_NEG_W : n->kind == NK_NEG_I ? OP_NEG_I : n->kind == NK_NEG_U ? OP_NEG_U :
                           n->kind == NK_INV_W ? OP_INV_W : OP_INV_U;
        emit(b, (VmOp){.op = op, .dst = dst, .src1 = a});
        break;
    }
    case NK_AND: {
        compile_expr_into(b, n->a, dst);
        const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = dst});
        compile_expr_into(b, n->b, dst);
        emit(b, (VmOp){.op = OP_BOOL, .dst = dst, .src1 = dst});
        patch_jmp(b, jz, b->len);
        break;
    }
    case NK_OR: {
        compile_expr_into(b, n->a, dst);
        const size_t jnz = emit(b, (VmOp){.op = OP_JNZ, .src1 = dst});
        compile_expr_into(b, n->b, dst);
        emit(b, (VmOp){.op = OP_BOOL, .dst = dst, .src1 = dst});
        const size_t jend = emit(b, (VmOp){.op = OP_JMP});
        patch_jmp(b, jnz, b->len);
        emit(b, (VmOp){.op = OP_MOVK, .dst = dst, .u.imm = 1});
        patch_jmp(b, jend, b->len);
        break;
    }
    case NK_IF: {
        const uint16_t cond = compile_expr(b, n->a, -1);
        const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = cond});
        b->next_reg = inner_base;
        compile_expr_into(b, n->b, dst);
        const size_t jend = emit(b, (VmOp){.op = OP_JMP});
        patch_jmp(b, jz, b->len);
        b->next_reg = inner_base;
        compile_expr_into(b, n->c, dst);
        patch_jmp(b, jend, b->len);
        break;
    }
    case NK_GIVEN: {
        for (int i = 0; i < n->n; i++) {
            b->next_reg = inner_base;
            compile_expr_into(b, n->ix[i], (uint16_t)n->into[i]);
        }
        b->next_reg = inner_base;
        compile_expr_into(b, n->a, dst);
        break;
    }
    case NK_WORD1: {
        const uint16_t a = compile_expr(b, n->a, -1);
        emit(b, (VmOp){.op = OP_WORD1, .dst = dst, .src1 = a, .u.ptr = n->call});
        break;
    }
    case NK_WORD2: {
        const uint16_t a = compile_expr(b, n->a, -1);
        const uint16_t br = compile_expr(b, n->b, -1);
        emit(b, (VmOp){.op = OP_WORD2, .dst = dst, .src1 = a, .src2 = br, .u.ptr = n->call});
        break;
    }
    case NK_WORD3: {
        Word3Desc *wd = vm_alloc(sizeof *wd);
        wd->fn = n->call;
        wd->a = compile_expr(b, n->a, -1);
        wd->b = compile_expr(b, n->b, -1);
        wd->c = compile_expr(b, n->c, -1);
        emit(b, (VmOp){.op = OP_WORD3, .dst = dst, .u.ptr = wd});
        break;
    }
    case NK_CALL: {
        CallDesc *cd = vm_alloc(sizeof *cd);
        cd->fn = n->fn; cd->argc = (uint16_t)n->n;
        for (int i = 0; i < n->n; i++) cd->args[i] = compile_expr(b, n->ix[i], -1);
        emit(b, (VmOp){.op = OP_CALL_FN, .dst = dst, .u.ptr = cd});
        break;
    }
    case NK_LAID1: {
        const uint16_t ix = compile_expr(b, n->ix[0], -1);
        const Reg *r = n->r;
        const uint8_t op = (r->bytes == 4 && !r->sign) ? OP_LD1_U32 :
                           (r->bytes == 4 && r->sign)  ? OP_LD1_I32 :
                           (r->bytes == 8 && !r->sign) ? OP_LD1_U64 :
                           (r->bytes == 8 && r->sign)  ? OP_LD1_I64 : OP_LD1_GEN;
        emit(b, (VmOp){.op = op, .dst = dst, .src1 = ix, .u.reg = n->r});
        break;
    }
    case NK_LAID: {
        if (n->r->dims == 2 && (n->r->bytes == 4 || n->r->bytes == 8) && (n->r->bytes == 8 || n->r->sign)) {
            const uint16_t i0 = compile_expr(b, n->ix[0], -1);
            const uint16_t i1 = compile_expr(b, n->ix[1], -1);
            emit(b, (VmOp){.op = n->r->bytes == 4 ? OP_LD2_I32 : OP_LD2_64, .dst = dst, .src1 = i0, .src2 = i1, .u.reg = n->r});
        } else {
            PlaceDesc *pd = vm_alloc(sizeof *pd);
            compile_place(b, n->r, n->ix, 0, 0, pd);
            emit(b, (VmOp){.op = OP_LD_GEN, .dst = dst, .u.ptr = pd});
        }
        break;
    }
    case NK_NEST: {
        const uint16_t ix = compile_expr(b, n->ix[0], -1);
        emit(b, (VmOp){.op = OP_LD_NEST, .dst = dst, .src1 = ix, .u.reg = n->r});
        break;
    }
    case NK_WIRE: {
        const uint16_t ix = compile_expr(b, n->ix[0], -1);
        emit(b, (VmOp){.op = OP_LD_WIRE, .dst = dst, .src1 = ix, .src2 = (uint16_t)n->wire, .aux = (uint8_t)(n->wires < 255 ? n->wires : 255), .u.reg = n->r});
        if (n->wires >= 255) {
            PlaceDesc *pd = vm_alloc(sizeof *pd);
            pd->r = n->r; pd->dims = 1; pd->ix[0] = ix; pd->wire = n->wire; pd->wires = n->wires;
            b->ops[b->len - 1] = (VmOp){.op = OP_LD_GEN, .dst = dst, .u.ptr = pd};
        }
        break;
    }
    default: {
        // Superinstruction: ((x ^ (x >> sh)) * mul) & mask  and  x ^ (x >> sh)
        if (n->kind == NK_BAND && counted(n->b) && n->a->kind == NK_MUL_W && counted(n->a->b) &&
            n->a->a->kind == NK_BXOR && n->a->a->a->kind == NK_VAR &&
            n->a->a->b->kind == NK_SHR_L && n->a->a->b->a->kind == NK_VAR &&
            n->a->a->a->slot == n->a->a->b->a->slot && counted(n->a->a->b->b)) {
            XshrMulDesc *xd = vm_alloc(sizeof *xd);
            xd->mul = n->a->b->k; xd->mask = n->b->k; xd->sh = (uint32_t)(n->a->a->b->b->k & 63u);
            emit(b, (VmOp){.op = OP_XSHRMUL_L, .dst = dst, .src1 = (uint16_t)n->a->a->a->slot, .u.ptr = xd});
            break;
        }
        if (n->kind == NK_BXOR && n->a->kind == NK_VAR && n->b->kind == NK_SHR_L &&
            n->b->a->kind == NK_VAR && n->a->slot == n->b->a->slot && counted(n->b->b)) {
            emit(b, (VmOp){.op = OP_XSHR_L, .dst = dst, .src1 = (uint16_t)n->a->slot, .u.imm = n->b->b->k & 63u});
            break;
        }
        const int iop = imm_op_for(n->kind);
        if (iop >= 0 && counted(n->b)) {
            const uint16_t a = compile_expr(b, n->a, -1);
            emit(b, (VmOp){.op = (uint8_t)iop, .dst = dst, .src1 = a, .u.imm = n->b->k});
        } else if (iop >= 0 && counted(n->a) && (n->kind == NK_ADD_W || n->kind == NK_ADD_I || n->kind == NK_ADD_U ||
                                                 n->kind == NK_MUL_W || n->kind == NK_MUL_I || n->kind == NK_MUL_U ||
                                                 n->kind == NK_BAND || n->kind == NK_BXOR || n->kind == NK_BOR ||
                                                 n->kind == NK_EQ || n->kind == NK_NE)) {
            const uint16_t br = compile_expr(b, n->b, -1);
            emit(b, (VmOp){.op = (uint8_t)iop, .dst = dst, .src1 = br, .u.imm = n->a->k});
        } else {
            const uint16_t a = compile_expr(b, n->a, -1);
            const uint16_t br = compile_expr(b, n->b, -1);
            emit(b, (VmOp){.op = reg_op_for(n->kind), .dst = dst, .src1 = a, .src2 = br});
        }
        break;
    }
    }
    b->next_reg = force_dst >= 0 ? saved : (int)dst + 1;
    return dst;
}

static int is_var_slot(const Node *n, int slot_id) { return n && n->kind == NK_VAR && n->slot == slot_id; }
static int is_var_plus_k(const Node *n, int slot_id, uint64_t k) {
    if (!n) return 0;
    if (k == 0 && is_var_slot(n, slot_id)) return 1;
    if ((n->kind == NK_ADD_I || n->kind == NK_ADD_U || n->kind == NK_ADD_W)) {
        if (is_var_slot(n->a, slot_id) && counted(n->b) && n->b->k == k) return 1;
        if (is_var_slot(n->b, slot_id) && counted(n->a) && n->a->k == k) return 1;
    }
    return 0;
}
static int is_laid1_at(const Node *n, Reg *r, int slot_id, uint64_t off) {
    return n && n->kind == NK_LAID1 && n->r == r && is_var_plus_k(n->ix[0], slot_id, off);
}

// Match affine-mask-or-shift expression over loop index `slot`: ((((slot * A + B) & M1) | C) << sh) & M2
static int match_lcg_rhs(const Node *e, int slot_id, VecLcgDesc *out) {
    uint64_t M2 = UINT64_MAX, M1 = UINT64_MAX, C = 0, A = 1, B = 0, sh_k = 0, sh_mask = 63;
    uint16_t sh_slot = 0; int sh_is_const = 1;
    const Node *cur = e;
    if (cur->kind == NK_BAND && counted(cur->b)) { M2 = cur->b->k; cur = cur->a; }
    if (cur->kind == NK_SHL_W || cur->kind == NK_SHL_I || cur->kind == NK_SHL_U) {
        sh_mask = cur->kind == NK_SHL_W ? 63u : 31u;
        if (counted(cur->b)) { sh_is_const = 1; sh_k = cur->b->k; }
        else if (cur->b->kind == NK_VAR && cur->b->slot != slot_id) { sh_is_const = 0; sh_slot = (uint16_t)cur->b->slot; }
        else return 0;
        cur = cur->a;
    }
    if (cur->kind == NK_BOR && counted(cur->b)) { C = cur->b->k; cur = cur->a; }
    if (cur->kind == NK_BAND && counted(cur->b)) { M1 = cur->b->k; cur = cur->a; }
    if (cur->kind == NK_ADD_W && counted(cur->b)) { B = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_ADD_W && counted(cur->a)) { B = cur->a->k; cur = cur->b; }
    if (cur->kind == NK_MUL_W && counted(cur->b)) { A = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_MUL_W && counted(cur->a)) { A = cur->a->k; cur = cur->b; }
    if (!is_var_slot(cur, slot_id)) return 0;
    out->A = A; out->B = B; out->M1 = M1; out->C = C; out->M2 = M2;
    out->sh_k = sh_k; out->sh_mask = sh_mask; out->sh_slot = sh_slot; out->sh_is_const = sh_is_const;
    return 1;
}

static void init_div_const(int64_t m, uint64_t *mu_out, int *shift_out) {
    const uint64_t um = (uint64_t)m;
    if (um && !(um & (um - 1u))) {
        *shift_out = __builtin_ctzll(um);
        *mu_out = 0;
    } else {
        *shift_out = -1;
        *mu_out = m >= 2 ? (uint64_t)((((unsigned __int128)1 << 64) - 1u) / um) : 0;
    }
}

static void compile_step(Builder *b, const Step *s);

static int try_compile_vec_each(Builder *b, const Step *each_s, const Step *body) {
    if (body->kind != SK_ACT1) return 0;
    Reg *dst = body->r;
    if (!dst->own || dst->dims != 1 || !dst->whole || (dst->bytes != 4 && dst->bytes != 8)) return 0;
    if (body->act != ADD && body->act != SUB && body->act != FLIP) return 0;
    const int loop_slot = each_s->slot;
    const Node *rhs = body->a;

    // 1. Loop-invariant ternary unswitching: dst[x] op= (cond ? e_t : e_f)
    if (is_var_slot(body->ix[0], loop_slot) && rhs->kind == NK_IF && is_pure(rhs->a) && !node_uses_slot(rhs->a, loop_slot)) {
        const int saved = b->next_reg;
        const uint16_t cond = compile_expr(b, rhs->a, -1);
        const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = cond});
        b->next_reg = saved;
        Step s_t = *body; s_t.a = rhs->b;
        Step e_t = *each_s; const Step *bt[1] = {&s_t}; e_t.s = bt;
        compile_step(b, &e_t);
        const size_t jend = emit(b, (VmOp){.op = OP_JMP});
        patch_jmp(b, jz, b->len);
        b->next_reg = saved;
        if (counted(rhs->c) && rhs->c->k == 0) {
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            emit(b, (VmOp){.op = OP_CHECK_BOUND, .src1 = end_r, .aux = (uint8_t)each_s->up, .u.reg = dst});
        } else {
            Step s_f = *body; s_f.a = rhs->c;
            Step e_f = *each_s; const Step *bf[1] = {&s_f}; e_f.s = bf;
            compile_step(b, &e_f);
        }
        patch_jmp(b, jend, b->len);
        b->next_reg = saved;
        return 1;
    }

    // 2. Vector register-to-register: each x < N { dst[x] (+|-|^)= src[x] }
    if (is_var_slot(body->ix[0], loop_slot) && rhs->kind == NK_LAID1 && rhs->r != dst &&
        is_var_slot(rhs->ix[0], loop_slot) && rhs->r->own && rhs->r->dims == 1 &&
        (rhs->r->bytes == 4 || rhs->r->bytes == 8)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        VecRRDesc *d = vm_alloc(sizeof *d);
        d->dst = dst; d->src = rhs->r; d->act = body->act; d->up = each_s->up;
        emit(b, (VmOp){.op = OP_VEC_RR, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 3. Vector affine-mask-or-shift: each x < N { dst[x] (+|-|^)= (((x*A+B)&M1)|C)<<sh & M2 }
    VecLcgDesc lcg;
    if (is_var_slot(body->ix[0], loop_slot) && match_lcg_rhs(rhs, loop_slot, &lcg)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        VecLcgDesc *d = vm_alloc(sizeof *d);
        *d = lcg; d->dst = dst; d->act = body->act; d->up = each_s->up;
        emit(b, (VmOp){.op = OP_VEC_LCG, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 4. Vector 3-point i32 stencil: each x < N { dst[x+1] (+|-)= (src[x] - 2*src[x+1] + src[x+2]) >> sh }
    if (dst->bytes == 4 && dst->sign && (body->act == ADD || body->act == SUB) &&
        is_var_plus_k(body->ix[0], loop_slot, 1) &&
        rhs->kind == NK_SHR_I && counted(rhs->b) &&
        rhs->a->kind == NK_ADD_I && rhs->a->a->kind == NK_SUB_I &&
        rhs->a->a->a->kind == NK_LAID1) {
        Reg *src = rhs->a->a->a->r;
        const Node *mid = rhs->a->a->b;
        const Node *hi = rhs->a->b;
        if (src != dst && src->own && src->dims == 1 && src->bytes == 4 && src->sign &&
            is_laid1_at(rhs->a->a->a, src, loop_slot, 0) &&
            is_laid1_at(hi, src, loop_slot, 2) &&
            mid->kind == NK_MUL_I &&
            ((counted(mid->a) && mid->a->k == 2 && is_laid1_at(mid->b, src, loop_slot, 1)) ||
             (counted(mid->b) && mid->b->k == 2 && is_laid1_at(mid->a, src, loop_slot, 1)))) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecStencil3Desc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->src = src; d->sh = (uint32_t)(rhs->b->k & 31u); d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_STENCIL3_I32, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }
    return 0;
}

static void compile_step(Builder *b, const Step *s) {
    const int saved = b->next_reg;
    switch (s->kind) {
    case SK_SKIP: break;
    case SK_SEQ:
        for (int i = 0; i < s->n; i++) { b->next_reg = saved; compile_step(b, s->s[i]); }
        break;
    case SK_ACT1: {
        const uint16_t ix = compile_expr(b, s->ix[0], -1);
        const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
        const Reg *r = s->r;
        const uint8_t op = (r->bytes == 4 && !r->sign) ? OP_ACT1_U32 :
                           (r->bytes == 4 && r->sign)  ? OP_ACT1_I32 :
                           (r->bytes == 8)             ? OP_ACT1_64  : OP_ACT1_GEN;
        emit(b, (VmOp){.op = op, .aux = (uint8_t)s->act, .src1 = ix, .src2 = val, .u.reg = s->r});
        break;
    }
    case SK_ACT: {
        if (s->r->own && s->r->dims == 2 && s->r->whole && (s->r->bytes == 4 || s->r->bytes == 8)) {
            const uint16_t i0 = compile_expr(b, s->ix[0], -1);
            const uint16_t i1 = compile_expr(b, s->ix[1], -1);
            const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = s->r->bytes == 4 ? OP_ACT2_I32 : OP_ACT2_64, .aux = (uint8_t)s->act, .dst = val, .src1 = i0, .src2 = i1, .u.reg = s->r});
        } else if (s->r->nest && s->r->whole) {
            const uint16_t ix = compile_expr(b, s->ix[0], -1);
            const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ACT_NEST, .aux = (uint8_t)s->act, .src1 = ix, .src2 = val, .u.reg = s->r});
        } else {
            ActGenDesc *d = vm_alloc(sizeof *d);
            compile_place(b, s->r, s->ix, s->wire, s->wires, &d->p);
            d->act = s->act;
            d->val_reg = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ACT_GEN, .u.ptr = d});
        }
        break;
    }
    case SK_SWAP: {
        SwapDesc *d = vm_alloc(sizeof *d);
        compile_place(b, s->r, s->ix, s->wire, s->wires, &d->a);
        compile_place(b, s->q, s->jx, s->wire2, s->wires2, &d->b);
        emit(b, (VmOp){.op = OP_SWAP, .u.ptr = d});
        break;
    }
    case SK_TRADE: {
        if (counted(s->a) && counted(s->b) && (int64_t)s->a->k > 0 && (int64_t)s->b->k > 0 &&
            s->r->own && s->q->own && s->r->dims == s->q->dims && (s->r->dims == 1 || s->r->dims == 2)) {
            TradeConstDesc *d = vm_alloc(sizeof *d);
            d->r = s->r; d->q = s->q;
            d->m = (int64_t)s->a->k; d->n = (int64_t)s->b->k;
            init_div_const(d->m, &d->mu_m, &d->shift_m);
            init_div_const(d->n, &d->mu_n, &d->shift_n);
            d->rx0 = compile_expr(b, s->ix[0], -1);
            if (s->r->dims == 2) d->rx1 = compile_expr(b, s->ix[1], -1);
            d->qx0 = compile_expr(b, s->jx[0], -1);
            if (s->q->dims == 2) d->qx1 = compile_expr(b, s->jx[1], -1);
            emit(b, (VmOp){.op = s->r->dims == 1 ? OP_TRADE_1D_CONST : OP_TRADE_2D_CONST, .u.ptr = d});
        } else {
            TradeGenDesc *d = vm_alloc(sizeof *d);
            d->m_reg = compile_expr(b, s->a, -1);
            d->n_reg = compile_expr(b, s->b, -1);
            compile_place(b, s->r, s->ix, s->wire, s->wires, &d->a);
            compile_place(b, s->q, s->jx, s->wire2, s->wires2, &d->b);
            emit(b, (VmOp){.op = OP_TRADE_GEN, .u.ptr = d});
        }
        break;
    }
    case SK_WHEN: {
        const uint16_t cond = compile_expr(b, s->a, -1);
        const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = cond});
        b->next_reg = saved;
        compile_step(b, s->s[0]);
        patch_jmp(b, jz, b->len);
        break;
    }
    case SK_LET: {
        compile_expr_into(b, s->a, (uint16_t)s->slot);
        b->next_reg = saved;
        compile_step(b, s->s[0]);
        break;
    }
    case SK_EACH: {
        if (try_compile_vec_each(b, s, s->s[0])) break;
        const uint16_t end_in = compile_expr(b, s->a, -1);
        if (s->up) {
            const uint16_t end_hold = alloc_reg(b);
            const size_t init = emit(b, (VmOp){.op = OP_FOR_UP_INIT, .dst = (uint16_t)s->slot, .src1 = end_in, .src2 = end_hold});
            const size_t body_start = b->len;
            const int loop_saved = b->next_reg;
            compile_step(b, s->s[0]);
            b->next_reg = loop_saved;
            const size_t nxt = emit(b, (VmOp){.op = OP_FOR_UP_NEXT, .dst = (uint16_t)s->slot, .src2 = end_hold});
            patch_jmp(b, nxt, body_start);
            patch_jmp(b, init, b->len);
        } else {
            const size_t init = emit(b, (VmOp){.op = OP_FOR_DN_INIT, .dst = (uint16_t)s->slot, .src1 = end_in});
            const size_t body_start = b->len;
            const int loop_saved = b->next_reg;
            compile_step(b, s->s[0]);
            b->next_reg = loop_saved;
            const size_t nxt = emit(b, (VmOp){.op = OP_FOR_DN_NEXT, .dst = (uint16_t)s->slot});
            patch_jmp(b, nxt, body_start);
            patch_jmp(b, init, b->len);
        }
        break;
    }
    case SK_ONCE: {
        OnceDesc *d = vm_alloc(sizeof *d);
        compile_place(b, s->r, s->ix, s->wire, s->wires, &d->p);
        d->now_reg = compile_expr(b, s->b, -1);
        d->is_reg = alloc_reg(b);
        d->z = s->z; d->tz = s->tz;
        const int hold_reg = b->next_reg;
        if (s->out) {
            const size_t chk = emit(b, (VmOp){.op = OP_ONCE_OUT_CHK, .u.ptr = d});
            const uint16_t cond = compile_expr(b, s->a, -1);
            const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = cond});
            emit(b, (VmOp){.op = OP_ONCE_SET, .aux = 1, .u.ptr = d});
            b->next_reg = hold_reg;
            compile_step(b, s->s[0]);
            d->jump_off = (int64_t)b->len - (int64_t)(chk + 1);
            patch_jmp(b, jz, b->len);
        } else {
            const size_t chk = emit(b, (VmOp){.op = OP_ONCE_IN_CHK, .u.ptr = d});
            compile_step(b, s->s[0]);
            b->next_reg = hold_reg;
            OnceDesc *d2 = vm_alloc(sizeof *d2);
            compile_place(b, s->r, s->ix, s->wire, s->wires, &d2->p);
            d2->z = s->z; d2->tz = s->tz;
            emit(b, (VmOp){.op = OP_ONCE_SET, .aux = 0, .u.ptr = d2});
            const uint16_t cond1 = compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ASK_NZ, .src1 = cond1});
            const size_t jend = emit(b, (VmOp){.op = OP_JMP});
            d->jump_off = (int64_t)b->len - (int64_t)(chk + 1);
            b->next_reg = hold_reg;
            const size_t echk = emit(b, (VmOp){.op = OP_ONCE_IN_ELSE, .u.ptr = d});
            const uint16_t cond2 = compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ASK_Z, .src1 = cond2});
            const size_t jend2 = emit(b, (VmOp){.op = OP_JMP});
            d->else_jump_off = (int64_t)b->len - (int64_t)(echk + 1);
            emit(b, (VmOp){.op = OP_ASK_TRUE});
            patch_jmp(b, jend, b->len);
            patch_jmp(b, jend2, b->len);
        }
        break;
    }
    case SK_LEND: {
        emit(b, (VmOp){.op = OP_LEND_ZERO, .src1 = (uint16_t)s->wire, .src2 = (uint16_t)s->wires});
        compile_step(b, s->s[0]);
        if (!s->strung) emit(b, (VmOp){.op = OP_LEND_CHECK, .src1 = (uint16_t)s->wire, .src2 = (uint16_t)s->wires});
        break;
    }
    }
    b->next_reg = saved;
}

static VmProg *compile_step_prog(const Step *root, int base_slots) {
    Builder b = {.next_reg = base_slots, .max_regs = base_slots};
    compile_step(&b, root);
    emit(&b, (VmOp){.op = OP_HALT});
    VmProg *p = vm_alloc(sizeof *p);
    p->ops = b.ops; p->len = b.len; p->max_regs = b.max_regs;
    return p;
}

static VmProg *compile_expr_prog(const Node *root, int base_slots) {
    Builder b = {.next_reg = base_slots, .max_regs = base_slots};
    const uint16_t res = compile_expr(&b, root, -1);
    emit(&b, (VmOp){.op = OP_HALT, .dst = res});
    VmProg *p = vm_alloc(sizeof *p);
    p->ops = b.ops; p->len = b.len; p->max_regs = b.max_regs;
    return p;
}

// ---------------------------------------------------------------- VM place helpers & execution loop

typedef struct { Reg *r; size_t idx; uint64_t *w; int is_own; } VmPlace;

static inline VmPlace resolve_place(const PlaceDesc *pd, uint64_t *regs) {
    Reg *r = pd->r;
    VmPlace at = {r, 0, NULL, 0};
    if (r->lent) {
        const uint64_t i = regs[pd->ix[0]];
        if (i >= (uint64_t)pd->wires) past(r, i, (uint64_t)pd->wires);
        at.w = regs + pd->wire + i;
    } else if (r->nest) {
        at.w = glean_nest_put(&M.token, r->key, regs[pd->ix[0]]);
    } else {
        uint64_t k = 0;
        for (int d = 0; d < pd->dims; d++) {
            const uint64_t i = regs[pd->ix[d]];
            if (i >= r->dim[d]) past(r, i, r->dim[d]);
            k = k * r->dim[d] + i;
        }
        at.idx = (size_t)k; at.is_own = 1;
    }
    return at;
}
static inline uint64_t vp_get(VmPlace at) { return at.is_own ? load_cell(at.r, at.idx) : fit(at.r, *at.w); }
static inline void vp_set(VmPlace at, uint64_t v) { if (at.is_own) store_cell(at.r, at.idx, v); else *at.w = fit(at.r, v); }

static uint64_t vm_run(const VmProg *prog, uint64_t *regs);

static uint64_t vm_call_fn(const CallDesc *cd, const uint64_t *regs) {
    uint64_t frame_buf[64];
    uint64_t *frame = cd->fn->prog->max_regs < 64 ? frame_buf : need(sizeof *frame * (size_t)(cd->fn->prog->max_regs + 1));
    for (uint16_t i = 0; i < cd->argc; i++) frame[i] = regs[cd->args[i]];
    const uint64_t res = vm_run(cd->fn->prog, frame);
    if (frame != frame_buf) free(frame);
    return res;
}

static uint64_t vm_run(const VmProg *prog, uint64_t *regs) {
    const VmOp *pc = prog->ops;
#if defined(__GNUC__) || defined(__clang__)
    __extension__ static void *const dispatch[OP_COUNT] = {
        [OP_HALT] = &&L_OP_HALT,
        [OP_MOV] = &&L_OP_MOV, [OP_MOVK] = &&L_OP_MOVK, [OP_I32] = &&L_OP_I32, [OP_U32] = &&L_OP_U32,
        [OP_ADD_W] = &&L_OP_ADD_W, [OP_ADD_I] = &&L_OP_ADD_I, [OP_ADD_U] = &&L_OP_ADD_U,
        [OP_SUB_W] = &&L_OP_SUB_W, [OP_SUB_I] = &&L_OP_SUB_I, [OP_SUB_U] = &&L_OP_SUB_U,
        [OP_MUL_W] = &&L_OP_MUL_W, [OP_MUL_I] = &&L_OP_MUL_I, [OP_MUL_U] = &&L_OP_MUL_U,
        [OP_BAND] = &&L_OP_BAND, [OP_BXOR] = &&L_OP_BXOR, [OP_BOR] = &&L_OP_BOR,
        [OP_SHL_I] = &&L_OP_SHL_I, [OP_SHL_U] = &&L_OP_SHL_U, [OP_SHL_W] = &&L_OP_SHL_W,
        [OP_SHR_I] = &&L_OP_SHR_I, [OP_SHR_U] = &&L_OP_SHR_U, [OP_SHR_L] = &&L_OP_SHR_L, [OP_SHR_W] = &&L_OP_SHR_W,
        [OP_LT_S] = &&L_OP_LT_S, [OP_LT_U] = &&L_OP_LT_U, [OP_LE_S] = &&L_OP_LE_S, [OP_LE_U] = &&L_OP_LE_U,
        [OP_GT_S] = &&L_OP_GT_S, [OP_GT_U] = &&L_OP_GT_U, [OP_GE_S] = &&L_OP_GE_S, [OP_GE_U] = &&L_OP_GE_U,
        [OP_EQ] = &&L_OP_EQ, [OP_NE] = &&L_OP_NE,
        [OP_DIV_I] = &&L_OP_DIV_I, [OP_DIV_U] = &&L_OP_DIV_U, [OP_DIV_L] = &&L_OP_DIV_L, [OP_DIV_W] = &&L_OP_DIV_W,
        [OP_MOD_I] = &&L_OP_MOD_I, [OP_MOD_U] = &&L_OP_MOD_U, [OP_MOD_L] = &&L_OP_MOD_L, [OP_MOD_W] = &&L_OP_MOD_W,
        [OP_ADD_WK] = &&L_OP_ADD_WK, [OP_ADD_IK] = &&L_OP_ADD_IK, [OP_ADD_UK] = &&L_OP_ADD_UK,
        [OP_SUB_WK] = &&L_OP_SUB_WK, [OP_SUB_IK] = &&L_OP_SUB_IK, [OP_SUB_UK] = &&L_OP_SUB_UK,
        [OP_MUL_WK] = &&L_OP_MUL_WK, [OP_MUL_IK] = &&L_OP_MUL_IK, [OP_MUL_UK] = &&L_OP_MUL_UK,
        [OP_BAND_K] = &&L_OP_BAND_K, [OP_BXOR_K] = &&L_OP_BXOR_K, [OP_BOR_K] = &&L_OP_BOR_K,
        [OP_SHL_WK] = &&L_OP_SHL_WK, [OP_SHL_IK] = &&L_OP_SHL_IK, [OP_SHL_UK] = &&L_OP_SHL_UK,
        [OP_SHR_LK] = &&L_OP_SHR_LK, [OP_SHR_WK] = &&L_OP_SHR_WK, [OP_SHR_IK] = &&L_OP_SHR_IK, [OP_SHR_UK] = &&L_OP_SHR_UK,
        [OP_LT_SK] = &&L_OP_LT_SK, [OP_LT_UK] = &&L_OP_LT_UK, [OP_LE_SK] = &&L_OP_LE_SK, [OP_GT_SK] = &&L_OP_GT_SK, [OP_GE_SK] = &&L_OP_GE_SK,
        [OP_EQ_K] = &&L_OP_EQ_K, [OP_NE_K] = &&L_OP_NE_K,
        [OP_NOT] = &&L_OP_NOT, [OP_BOOL] = &&L_OP_BOOL, [OP_NEG_W] = &&L_OP_NEG_W, [OP_NEG_I] = &&L_OP_NEG_I, [OP_NEG_U] = &&L_OP_NEG_U,
        [OP_INV_W] = &&L_OP_INV_W, [OP_INV_U] = &&L_OP_INV_U,
        [OP_JMP] = &&L_OP_JMP, [OP_JZ] = &&L_OP_JZ, [OP_JNZ] = &&L_OP_JNZ,
        [OP_FOR_UP_INIT] = &&L_OP_FOR_UP_INIT, [OP_FOR_UP_NEXT] = &&L_OP_FOR_UP_NEXT,
        [OP_FOR_DN_INIT] = &&L_OP_FOR_DN_INIT, [OP_FOR_DN_NEXT] = &&L_OP_FOR_DN_NEXT,
        [OP_LD1_U32] = &&L_OP_LD1_U32, [OP_LD1_I32] = &&L_OP_LD1_I32, [OP_LD1_U64] = &&L_OP_LD1_U64, [OP_LD1_I64] = &&L_OP_LD1_I64, [OP_LD1_GEN] = &&L_OP_LD1_GEN,
        [OP_LD2_I32] = &&L_OP_LD2_I32, [OP_LD2_64] = &&L_OP_LD2_64, [OP_LD_GEN] = &&L_OP_LD_GEN, [OP_LD_NEST] = &&L_OP_LD_NEST, [OP_LD_WIRE] = &&L_OP_LD_WIRE,
        [OP_ACT1_U32] = &&L_OP_ACT1_U32, [OP_ACT1_I32] = &&L_OP_ACT1_I32, [OP_ACT1_64] = &&L_OP_ACT1_64, [OP_ACT1_GEN] = &&L_OP_ACT1_GEN,
        [OP_ACT2_I32] = &&L_OP_ACT2_I32, [OP_ACT2_64] = &&L_OP_ACT2_64, [OP_ACT_NEST] = &&L_OP_ACT_NEST, [OP_ACT_GEN] = &&L_OP_ACT_GEN,
        [OP_SWAP] = &&L_OP_SWAP, [OP_TRADE_1D_CONST] = &&L_OP_TRADE_1D_CONST, [OP_TRADE_2D_CONST] = &&L_OP_TRADE_2D_CONST, [OP_TRADE_GEN] = &&L_OP_TRADE_GEN,
        [OP_ONCE_OUT_CHK] = &&L_OP_ONCE_OUT_CHK, [OP_ONCE_SET] = &&L_OP_ONCE_SET, [OP_ONCE_IN_CHK] = &&L_OP_ONCE_IN_CHK, [OP_ONCE_IN_ELSE] = &&L_OP_ONCE_IN_ELSE,
        [OP_ASK_NZ] = &&L_OP_ASK_NZ, [OP_ASK_Z] = &&L_OP_ASK_Z, [OP_ASK_TRUE] = &&L_OP_ASK_TRUE,
        [OP_LEND_ZERO] = &&L_OP_LEND_ZERO, [OP_LEND_CHECK] = &&L_OP_LEND_CHECK,
        [OP_WORD1] = &&L_OP_WORD1, [OP_WORD2] = &&L_OP_WORD2, [OP_WORD3] = &&L_OP_WORD3, [OP_CALL_FN] = &&L_OP_CALL_FN,
        [OP_VEC_RR] = &&L_OP_VEC_RR, [OP_VEC_LCG] = &&L_OP_VEC_LCG, [OP_VEC_STENCIL3_I32] = &&L_OP_VEC_STENCIL3_I32, [OP_CHECK_BOUND] = &&L_OP_CHECK_BOUND,
        [OP_XSHR_L] = &&L_OP_XSHR_L, [OP_XSHRMUL_L] = &&L_OP_XSHRMUL_L
    };
    #define VM_DISPATCH() do { op = *pc++; goto *dispatch[op.op]; } while (0)
    #define VM_CASE(name) L_##name:
    VmOp op;
    VM_DISPATCH();
#else
    #define VM_DISPATCH() continue
    #define VM_CASE(name) case name:
    for (;;) {
        const VmOp op = *pc++;
        switch (op.op) {
#endif
    VM_CASE(OP_HALT) return regs[op.dst];
    VM_CASE(OP_MOV)  regs[op.dst] = regs[op.src1]; VM_DISPATCH();
    VM_CASE(OP_MOVK) regs[op.dst] = op.u.imm; VM_DISPATCH();
    VM_CASE(OP_I32)  regs[op.dst] = I(regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_U32)  regs[op.dst] = U(regs[op.src1]); VM_DISPATCH();

    VM_CASE(OP_ADD_W) regs[op.dst] = regs[op.src1] + regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_ADD_I) regs[op.dst] = I(regs[op.src1] + regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_ADD_U) regs[op.dst] = U(regs[op.src1] + regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_SUB_W) regs[op.dst] = regs[op.src1] - regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_SUB_I) regs[op.dst] = I(regs[op.src1] - regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_SUB_U) regs[op.dst] = U(regs[op.src1] - regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_MUL_W) regs[op.dst] = regs[op.src1] * regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_MUL_I) regs[op.dst] = I(regs[op.src1] * regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_MUL_U) regs[op.dst] = U(regs[op.src1] * regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_BAND)  regs[op.dst] = regs[op.src1] & regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_BXOR)  regs[op.dst] = regs[op.src1] ^ regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_BOR)   regs[op.dst] = regs[op.src1] | regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_SHL_I) regs[op.dst] = I((uint32_t)regs[op.src1] << (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHL_U) regs[op.dst] = U((uint32_t)regs[op.src1] << (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHL_W) regs[op.dst] = regs[op.src1] << (regs[op.src2] & 63u); VM_DISPATCH();
    VM_CASE(OP_SHR_I) regs[op.dst] = I((int32_t)regs[op.src1] >> (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_U) regs[op.dst] = U((uint32_t)regs[op.src1] >> (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_L) regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >> (regs[op.src2] & 63u)); VM_DISPATCH();
    VM_CASE(OP_SHR_W) regs[op.dst] = regs[op.src1] >> (regs[op.src2] & 63u); VM_DISPATCH();
    VM_CASE(OP_LT_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] < (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_LT_U)  regs[op.dst] = (uint64_t)(regs[op.src1] < regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_LE_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] <= (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_LE_U)  regs[op.dst] = (uint64_t)(regs[op.src1] <= regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GT_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] > (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GT_U)  regs[op.dst] = (uint64_t)(regs[op.src1] > regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GE_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >= (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GE_U)  regs[op.dst] = (uint64_t)(regs[op.src1] >= regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_EQ)    regs[op.dst] = (uint64_t)(regs[op.src1] == regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_NE)    regs[op.dst] = (uint64_t)(regs[op.src1] != regs[op.src2]); VM_DISPATCH();

    VM_CASE(OP_DIV_I) { const int32_t a = (int32_t)regs[op.src1], b = (int32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = (uint64_t)(int64_t)(b == -1 ? (int32_t)(0u - (uint32_t)a) : a / b); VM_DISPATCH(); }
    VM_CASE(OP_DIV_U) { const uint32_t a = (uint32_t)regs[op.src1], b = (uint32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = a / b; VM_DISPATCH(); }
    VM_CASE(OP_DIV_L) { const int64_t a = (int64_t)regs[op.src1], b = (int64_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = b == -1 ? 0 - (uint64_t)a : (uint64_t)(a / b); VM_DISPATCH(); }
    VM_CASE(OP_DIV_W) { const uint64_t a = regs[op.src1], b = regs[op.src2]; if (!b) nothing(); regs[op.dst] = a / b; VM_DISPATCH(); }
    VM_CASE(OP_MOD_I) { const int32_t a = (int32_t)regs[op.src1], b = (int32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = (uint64_t)(int64_t)(b == -1 ? 0 : a % b); VM_DISPATCH(); }
    VM_CASE(OP_MOD_U) { const uint32_t a = (uint32_t)regs[op.src1], b = (uint32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = a % b; VM_DISPATCH(); }
    VM_CASE(OP_MOD_L) { const int64_t a = (int64_t)regs[op.src1], b = (int64_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = b == -1 ? 0 : (uint64_t)(a % b); VM_DISPATCH(); }
    VM_CASE(OP_MOD_W) { const uint64_t a = regs[op.src1], b = regs[op.src2]; if (!b) nothing(); regs[op.dst] = a % b; VM_DISPATCH(); }

    VM_CASE(OP_ADD_WK) regs[op.dst] = regs[op.src1] + op.u.imm; VM_DISPATCH();
    VM_CASE(OP_ADD_IK) regs[op.dst] = I(regs[op.src1] + op.u.imm); VM_DISPATCH();
    VM_CASE(OP_ADD_UK) regs[op.dst] = U(regs[op.src1] + op.u.imm); VM_DISPATCH();
    VM_CASE(OP_SUB_WK) regs[op.dst] = regs[op.src1] - op.u.imm; VM_DISPATCH();
    VM_CASE(OP_SUB_IK) regs[op.dst] = I(regs[op.src1] - op.u.imm); VM_DISPATCH();
    VM_CASE(OP_SUB_UK) regs[op.dst] = U(regs[op.src1] - op.u.imm); VM_DISPATCH();
    VM_CASE(OP_MUL_WK) regs[op.dst] = regs[op.src1] * op.u.imm; VM_DISPATCH();
    VM_CASE(OP_MUL_IK) regs[op.dst] = I(regs[op.src1] * op.u.imm); VM_DISPATCH();
    VM_CASE(OP_MUL_UK) regs[op.dst] = U(regs[op.src1] * op.u.imm); VM_DISPATCH();
    VM_CASE(OP_BAND_K) regs[op.dst] = regs[op.src1] & op.u.imm; VM_DISPATCH();
    VM_CASE(OP_BXOR_K) regs[op.dst] = regs[op.src1] ^ op.u.imm; VM_DISPATCH();
    VM_CASE(OP_BOR_K)  regs[op.dst] = regs[op.src1] | op.u.imm; VM_DISPATCH();
    VM_CASE(OP_SHL_WK) regs[op.dst] = regs[op.src1] << (op.u.imm & 63u); VM_DISPATCH();
    VM_CASE(OP_SHL_IK) regs[op.dst] = I((uint32_t)regs[op.src1] << (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHL_UK) regs[op.dst] = U((uint32_t)regs[op.src1] << (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_LK) regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >> (op.u.imm & 63u)); VM_DISPATCH();
    VM_CASE(OP_SHR_WK) regs[op.dst] = regs[op.src1] >> (op.u.imm & 63u); VM_DISPATCH();
    VM_CASE(OP_SHR_IK) regs[op.dst] = I((int32_t)regs[op.src1] >> (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_UK) regs[op.dst] = U((uint32_t)regs[op.src1] >> (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_LT_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] < op.u.simm); VM_DISPATCH();
    VM_CASE(OP_LT_UK)  regs[op.dst] = (uint64_t)(regs[op.src1] < op.u.imm); VM_DISPATCH();
    VM_CASE(OP_LE_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] <= op.u.simm); VM_DISPATCH();
    VM_CASE(OP_GT_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] > op.u.simm); VM_DISPATCH();
    VM_CASE(OP_GE_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >= op.u.simm); VM_DISPATCH();
    VM_CASE(OP_EQ_K)   regs[op.dst] = (uint64_t)(regs[op.src1] == op.u.imm); VM_DISPATCH();
    VM_CASE(OP_NE_K)   regs[op.dst] = (uint64_t)(regs[op.src1] != op.u.imm); VM_DISPATCH();

    VM_CASE(OP_NOT)   regs[op.dst] = (uint64_t)(!regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_BOOL)  regs[op.dst] = (uint64_t)(!!regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_NEG_W) regs[op.dst] = 0 - regs[op.src1]; VM_DISPATCH();
    VM_CASE(OP_NEG_I) regs[op.dst] = I(0 - regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_NEG_U) regs[op.dst] = U(0 - regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_INV_W) regs[op.dst] = ~regs[op.src1]; VM_DISPATCH();
    VM_CASE(OP_INV_U) regs[op.dst] = (uint32_t)~regs[op.src1]; VM_DISPATCH();

    VM_CASE(OP_JMP) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JZ)  if (!regs[op.src1]) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JNZ) if (regs[op.src1]) pc += op.u.simm; VM_DISPATCH();

    VM_CASE(OP_FOR_UP_INIT) {
        const int32_t end = (int32_t)regs[op.src1];
        regs[op.dst] = 0; regs[op.src2] = (uint64_t)(int64_t)end;
        if (end <= 0) pc += op.u.simm;
        VM_DISPATCH();
    }
    VM_CASE(OP_FOR_UP_NEXT) {
        const int32_t x = (int32_t)regs[op.dst] + 1;
        if (x < (int32_t)regs[op.src2]) { regs[op.dst] = (uint64_t)(int64_t)x; pc += op.u.simm; }
        VM_DISPATCH();
    }
    VM_CASE(OP_FOR_DN_INIT) {
        const int32_t end = (int32_t)regs[op.src1];
        if (end <= 0) pc += op.u.simm;
        else regs[op.dst] = (uint64_t)(int64_t)(end - 1);
        VM_DISPATCH();
    }
    VM_CASE(OP_FOR_DN_NEXT) {
        const int32_t x = (int32_t)regs[op.dst];
        if (x > 0) { regs[op.dst] = (uint64_t)(int64_t)(x - 1); pc += op.u.simm; }
        VM_DISPATCH();
    }

    VM_CASE(OP_LD1_U32) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = ((const uint32_t *)(r->world->mem + r->off))[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_I32) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = (uint64_t)(int64_t)((const int32_t *)(r->world->mem + r->off))[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_U64) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = ((const uint64_t *)(r->world->mem + r->off))[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_I64) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = ((const uint64_t *)(r->world->mem + r->off))[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_GEN) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = load_cell(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_LD2_I32) {
        const Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        regs[op.dst] = (uint64_t)(int64_t)((const int32_t *)(r->world->mem + r->off))[i0 * r->dim[1] + i1];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD2_64) {
        const Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        regs[op.dst] = ((const uint64_t *)(r->world->mem + r->off))[i0 * r->dim[1] + i1];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_GEN) {
        const PlaceDesc *pd = op.u.ptr;
        regs[op.dst] = vp_get(resolve_place(pd, regs));
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_NEST) {
        const Reg *r = op.u.reg;
        regs[op.dst] = fit(r, glean_nest_get(&M.token, r->key, regs[op.src1]));
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_WIRE) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= (uint64_t)op.aux) past(r, i, (uint64_t)op.aux);
        regs[op.dst] = fit(r, regs[op.src2 + i]);
        VM_DISPATCH();
    }

    VM_CASE(OP_ACT1_U32) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        uint32_t *p = (uint32_t *)(r->world->mem + r->off);
        const uint32_t old = p[i], x = (uint32_t)regs[op.src2];
        p[i] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0u - old;
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_I32) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        uint32_t *p = (uint32_t *)(r->world->mem + r->off);
        const uint32_t old = p[i], x = (uint32_t)regs[op.src2];
        p[i] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0u - old;
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_64) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        uint64_t *p = (uint64_t *)(r->world->mem + r->off);
        const uint64_t old = p[i], x = regs[op.src2];
        p[i] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old;
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_GEN) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        const uint64_t old = load_cell(r, (size_t)i), x = op.aux == TURN ? 0 : regs[op.src2];
        store_cell(r, (size_t)i, op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT2_I32) {
        Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        const size_t k = (size_t)(i0 * r->dim[1] + i1);
        uint32_t *p = (uint32_t *)(r->world->mem + r->off);
        const uint32_t old = p[k], x = (uint32_t)regs[op.dst];
        p[k] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0u - old;
        mark_dirty(r, k);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT2_64) {
        Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        const size_t k = (size_t)(i0 * r->dim[1] + i1);
        uint64_t *p = (uint64_t *)(r->world->mem + r->off);
        const uint64_t old = p[k], x = regs[op.dst];
        p[k] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old;
        mark_dirty(r, k);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_NEST) {
        const Reg *r = op.u.reg;
        uint64_t *w = glean_nest_put(&M.token, r->key, regs[op.src1]);
        const uint64_t old = fit(r, *w), x = op.aux == TURN ? 0 : regs[op.src2];
        *w = fit(r, op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_GEN) {
        const ActGenDesc *d = op.u.ptr;
        const Reg *r = d->p.r;
        const VmPlace at = resolve_place(&d->p, regs);
        const uint64_t old = vp_get(at), x = d->act == TURN ? 0 : regs[d->val_reg];
        const uint64_t v = d->act == ADD ? old + x : d->act == SUB ? old - x : d->act == FLIP ? old ^ x : 0 - old;
        if (r->whole) { vp_set(at, v); VM_DISPATCH(); }
        if (r->masked) { vp_set(at, v & r->mask); VM_DISPATCH(); }
        const int32_t lo = (int32_t)r->lo, m = (int32_t)(uint64_t)r->m;
        if (!m) stop("%s: %s goes round in more numbers than its steps are counted in", M.law, r->name);
        if (d->act == TURN) { vp_set(at, (uint64_t)(int64_t)glean_round(0, (int32_t)(0 - old), lo, m)); VM_DISPATCH(); }
        if (d->act == FLIP) { vp_set(at, (uint64_t)(r->lo + (int64_t)((uint64_t)((int64_t)old - r->lo) ^ (uint64_t)glean_rest((int64_t)x, (int64_t)(uint64_t)r->m)))); VM_DISPATCH(); }
        ask((int64_t)x == (int64_t)(int32_t)x);
        vp_set(at, (uint64_t)(int64_t)glean_round((int32_t)old, (int32_t)(d->act == SUB ? 0 - x : x), lo, m));
        VM_DISPATCH();
    }

    VM_CASE(OP_SWAP) {
        const SwapDesc *d = op.u.ptr;
        const VmPlace a = resolve_place(&d->a, regs), b = resolve_place(&d->b, regs);
        const uint64_t x = vp_get(a), y = vp_get(b);
        vp_set(a, y); vp_set(b, x);
        VM_DISPATCH();
    }
    VM_CASE(OP_TRADE_1D_CONST) {
        const TradeConstDesc *d = op.u.ptr;
        Reg *r = d->r, *q = d->q;
        const uint64_t ir = regs[d->rx0], iq = regs[d->qx0];
        if (ir >= r->dim[0]) past(r, ir, r->dim[0]);
        if (iq >= q->dim[0]) past(q, iq, q->dim[0]);
        const int64_t a = (int64_t)load_cell(r, (size_t)ir), b = (int64_t)load_cell(q, (size_t)iq);
        int64_t rem_a, rem_b, p, qv;
        const int64_t u = ediv_const(a, d->m, d->mu_m, d->shift_m, &rem_a);
        const int64_t w = ediv_const(b, d->n, d->mu_n, d->shift_n, &rem_b);
        M.asked += 3;
        const int ok1 = !__builtin_mul_overflow(u, d->n, &p) && !__builtin_add_overflow(p, rem_b, &p) && same(r->t, fit(r, (uint64_t)p), I64, (uint64_t)p);
        const int ok2 = !__builtin_mul_overflow(w, d->m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv) && same(q->t, fit(q, (uint64_t)qv), I64, (uint64_t)qv);
        M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
        store_cell(r, (size_t)ir, (uint64_t)u * (uint64_t)d->n + (uint64_t)rem_b);
        store_cell(q, (size_t)iq, (uint64_t)w * (uint64_t)d->m + (uint64_t)rem_a);
        VM_DISPATCH();
    }
    VM_CASE(OP_TRADE_2D_CONST) {
        const TradeConstDesc *d = op.u.ptr;
        Reg *r = d->r, *q = d->q;
        const uint64_t r0 = regs[d->rx0], r1 = regs[d->rx1], q0 = regs[d->qx0], q1 = regs[d->qx1];
        if (r0 >= r->dim[0]) past(r, r0, r->dim[0]);
        if (r1 >= r->dim[1]) past(r, r1, r->dim[1]);
        if (q0 >= q->dim[0]) past(q, q0, q->dim[0]);
        if (q1 >= q->dim[1]) past(q, q1, q->dim[1]);
        const size_t ir = (size_t)(r0 * r->dim[1] + r1), iq = (size_t)(q0 * q->dim[1] + q1);
        const int64_t a = (int64_t)load_cell(r, ir), b = (int64_t)load_cell(q, iq);
        int64_t rem_a, rem_b, p, qv;
        const int64_t u = ediv_const(a, d->m, d->mu_m, d->shift_m, &rem_a);
        const int64_t w = ediv_const(b, d->n, d->mu_n, d->shift_n, &rem_b);
        M.asked += 3;
        const int ok1 = !__builtin_mul_overflow(u, d->n, &p) && !__builtin_add_overflow(p, rem_b, &p) && same(r->t, fit(r, (uint64_t)p), I64, (uint64_t)p);
        const int ok2 = !__builtin_mul_overflow(w, d->m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv) && same(q->t, fit(q, (uint64_t)qv), I64, (uint64_t)qv);
        M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
        store_cell(r, ir, (uint64_t)u * (uint64_t)d->n + (uint64_t)rem_b);
        store_cell(q, iq, (uint64_t)w * (uint64_t)d->m + (uint64_t)rem_a);
        VM_DISPATCH();
    }
    VM_CASE(OP_TRADE_GEN) {
        const TradeGenDesc *d = op.u.ptr;
        const int64_t m = (int64_t)regs[d->m_reg], n = (int64_t)regs[d->n_reg];
        const VmPlace pa = resolve_place(&d->a, regs), pb = resolve_place(&d->b, regs);
        const int64_t a = (int64_t)vp_get(pa), b = (int64_t)vp_get(pb); int64_t p, qv;
        ask(m > 0 && n > 0);
        if (!m || !n) stop("%s: %s and %s trade by nothing", M.law, d->a.r->name, d->b.r->name);
        const int64_t rv = m == -1 ? 0 : glean_rest(a, m), tv = n == -1 ? 0 : glean_rest(b, n);
        const int64_t x = (int64_t)((uint64_t)a - (uint64_t)rv), y = (int64_t)((uint64_t)b - (uint64_t)tv);
        const int64_t u = m == -1 ? (int64_t)(0 - (uint64_t)x) : x / m, w = n == -1 ? (int64_t)(0 - (uint64_t)y) : y / n;
        ask(!__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, tv, &p) && same(d->a.r->t, fit(d->a.r, (uint64_t)p), I64, (uint64_t)p));
        ask(!__builtin_mul_overflow(w, m, &qv) && !__builtin_add_overflow(qv, rv, &qv) && same(d->b.r->t, fit(d->b.r, (uint64_t)qv), I64, (uint64_t)qv));
        vp_set(pa, (uint64_t)u * (uint64_t)n + (uint64_t)tv);
        vp_set(pb, (uint64_t)w * (uint64_t)m + (uint64_t)rv);
        VM_DISPATCH();
    }

    VM_CASE(OP_ONCE_OUT_CHK) {
        const OnceDesc *d = op.u.ptr;
        const Reg *r = d->p.r;
        const uint64_t now = regs[d->now_reg], is = vp_get(resolve_place(&d->p, regs));
        regs[d->is_reg] = is;
        ask((int64_t)now != d->z && same(r->t, fit(r, now), I64, now) && !same(r->t, is, I64, now));
        if (!same(r->t, is, d->tz, (uint64_t)d->z)) pc += d->jump_off;
        VM_DISPATCH();
    }
    VM_CASE(OP_ONCE_SET) {
        const OnceDesc *d = op.u.ptr;
        const VmPlace at = resolve_place(&d->p, regs);
        vp_set(at, op.aux ? regs[d->now_reg] : (uint64_t)d->z);
        VM_DISPATCH();
    }
    VM_CASE(OP_ONCE_IN_CHK) {
        const OnceDesc *d = op.u.ptr;
        const Reg *r = d->p.r;
        const uint64_t now = regs[d->now_reg], is = vp_get(resolve_place(&d->p, regs));
        regs[d->is_reg] = is;
        if (is != fit(r, now)) pc += d->jump_off;
        VM_DISPATCH();
    }
    VM_CASE(OP_ONCE_IN_ELSE) {
        const OnceDesc *d = op.u.ptr;
        if (!same(d->p.r->t, regs[d->is_reg], d->tz, (uint64_t)d->z)) pc += d->else_jump_off;
        VM_DISPATCH();
    }
    VM_CASE(OP_ASK_NZ)   ask(regs[op.src1] != 0); VM_DISPATCH();
    VM_CASE(OP_ASK_Z)    ask(regs[op.src1] == 0); VM_DISPATCH();
    VM_CASE(OP_ASK_TRUE) ask(1); VM_DISPATCH();

    VM_CASE(OP_LEND_ZERO)  memset(regs + op.src1, 0, sizeof *regs * (size_t)op.src2); VM_DISPATCH();
    VM_CASE(OP_LEND_CHECK) { for (uint16_t i = 0; i < op.src2; i++) ask(regs[op.src1 + i] == 0); VM_DISPATCH(); }

    VM_CASE(OP_WORD1) regs[op.dst] = (uint64_t)((int64_t (*)(int64_t))op.u.ptr)((int64_t)regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_WORD2) regs[op.dst] = (uint64_t)((int64_t (*)(int64_t, int64_t))op.u.ptr)((int64_t)regs[op.src1], (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_WORD3) {
        const Word3Desc *wd = op.u.ptr;
        regs[op.dst] = (uint64_t)((int64_t (*)(int64_t, int64_t, int64_t))wd->fn)((int64_t)regs[wd->a], (int64_t)regs[wd->b], (int64_t)regs[wd->c]);
        VM_DISPATCH();
    }
    VM_CASE(OP_CALL_FN) {
        regs[op.dst] = vm_call_fn((const CallDesc *)op.u.ptr, regs);
        VM_DISPATCH();
    }

    VM_CASE(OP_VEC_RR) {
        const VecRRDesc *d = op.u.ptr;
        const int32_t end = (int32_t)regs[op.src1];
        if (end > 0) {
            const uint64_t uend = (uint64_t)end;
            if (uend > d->dst->dim[0] || uend > d->src->dim[0]) {
                if (d->up) {
                    const uint64_t lim = d->dst->dim[0] < d->src->dim[0] ? d->dst->dim[0] : d->src->dim[0];
                    if (lim >= d->dst->dim[0]) past(d->dst, lim, d->dst->dim[0]);
                    past(d->src, lim, d->src->dim[0]);
                } else {
                    const uint64_t bad = uend - 1u;
                    if (bad >= d->dst->dim[0]) past(d->dst, bad, d->dst->dim[0]);
                    past(d->src, bad, d->src->dim[0]);
                }
            }
            if (d->dst->bytes == 4 && d->src->bytes == 4) {
                uint32_t *dp = (uint32_t *)(d->dst->world->mem + d->dst->off);
                const uint32_t *sp = (const uint32_t *)(d->src->world->mem + d->src->off);
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
            } else if (d->dst->bytes == 8 && d->src->bytes == 8) {
                uint64_t *dp = (uint64_t *)(d->dst->world->mem + d->dst->off);
                const uint64_t *sp = (const uint64_t *)(d->src->world->mem + d->src->off);
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
            } else if (d->dst->bytes == 8 && d->src->bytes == 4) {
                uint64_t *dp = (uint64_t *)(d->dst->world->mem + d->dst->off);
                if (d->src->sign) {
                    const int32_t *sp = (const int32_t *)(d->src->world->mem + d->src->off);
                    if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint64_t)(int64_t)sp[i];
                    else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
                    else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
                } else {
                    const uint32_t *sp = (const uint32_t *)(d->src->world->mem + d->src->off);
                    if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
                    else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
                    else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
                }
            } else {
                uint32_t *dp = (uint32_t *)(d->dst->world->mem + d->dst->off);
                const uint64_t *sp = (const uint64_t *)(d->src->world->mem + d->src->off);
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint32_t)sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint32_t)sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint32_t)sp[i];
            }
            mark_dirty_range(d->dst, 0, (size_t)end);
        }
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_LCG) {
        const VecLcgDesc *d = op.u.ptr;
        const int32_t end = (int32_t)regs[op.src1];
        if (end > 0) {
            if ((uint64_t)end > d->dst->dim[0]) past(d->dst, d->up ? d->dst->dim[0] : (uint64_t)(end - 1), d->dst->dim[0]);
            const uint64_t A = d->A, B = d->B, M1 = d->M1, C = d->C, M2 = d->M2;
            const uint64_t sh = (d->sh_is_const ? d->sh_k : regs[d->sh_slot]) & d->sh_mask;
            if (d->dst->bytes == 4) {
                uint32_t *dp = (uint32_t *)(d->dst->world->mem + d->dst->off);
                if (d->act == ADD) {
                    for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += (uint32_t)((((((uint64_t)i * A + B) & M1) | C) << sh) & M2);
                } else if (d->act == SUB) {
                    for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= (uint32_t)((((((uint64_t)i * A + B) & M1) | C) << sh) & M2);
                } else {
                    for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= (uint32_t)((((((uint64_t)i * A + B) & M1) | C) << sh) & M2);
                }
            } else {
                uint64_t *dp = (uint64_t *)(d->dst->world->mem + d->dst->off);
                if (d->act == ADD) {
                    for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += (((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
                } else if (d->act == SUB) {
                    for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= (((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
                } else {
                    for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= (((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
                }
            }
            mark_dirty_range(d->dst, 0, (size_t)end);
        }
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_STENCIL3_I32) {
        const VecStencil3Desc *d = op.u.ptr;
        const int32_t end = (int32_t)regs[op.src1];
        if (end > 0) {
            if ((uint64_t)end + 1u > d->dst->dim[0]) past(d->dst, d->up ? d->dst->dim[0] : (uint64_t)end, d->dst->dim[0]);
            if ((uint64_t)end + 2u > d->src->dim[0]) past(d->src, d->up ? d->src->dim[0] : (uint64_t)end + 1u, d->src->dim[0]);
            int32_t *dp = (int32_t *)(d->dst->world->mem + d->dst->off);
            const int32_t *sp = (const int32_t *)(d->src->world->mem + d->src->off);
            const uint32_t sh = d->sh;
            if (d->act == ADD) {
                for (int32_t i = 0; i < end; i++) {
                    const int32_t lap = (int32_t)((uint32_t)sp[i] - 2u * (uint32_t)sp[i + 1] + (uint32_t)sp[i + 2]);
                    dp[i + 1] = (int32_t)((uint32_t)dp[i + 1] + (uint32_t)(lap >> sh));
                }
            } else {
                for (int32_t i = 0; i < end; i++) {
                    const int32_t lap = (int32_t)((uint32_t)sp[i] - 2u * (uint32_t)sp[i + 1] + (uint32_t)sp[i + 2]);
                    dp[i + 1] = (int32_t)((uint32_t)dp[i + 1] - (uint32_t)(lap >> sh));
                }
            }
            mark_dirty_range(d->dst, 1, (size_t)end + 1u);
        }
        VM_DISPATCH();
    }
    VM_CASE(OP_CHECK_BOUND) {
        const Reg *r = op.u.reg;
        const int32_t end = (int32_t)regs[op.src1];
        if (end > 0 && (uint64_t)end > r->dim[0]) past(r, op.aux ? r->dim[0] : (uint64_t)(end - 1), r->dim[0]);
        VM_DISPATCH();
    }
    VM_CASE(OP_XSHR_L) {
        const uint64_t v = regs[op.src1];
        regs[op.dst] = v ^ (uint64_t)((int64_t)v >> op.u.imm);
        VM_DISPATCH();
    }
    VM_CASE(OP_XSHRMUL_L) {
        const XshrMulDesc *xd = op.u.ptr;
        const uint64_t v = regs[op.src1];
        regs[op.dst] = ((v ^ (uint64_t)((int64_t)v >> xd->sh)) * xd->mul) & xd->mask;
        VM_DISPATCH();
    }
#if !(defined(__GNUC__) || defined(__clang__))
        }
    }
#endif
    #undef VM_DISPATCH
    #undef VM_CASE
}

// ---------------------------------------------------------------- journey expression evaluator (runs outside hot laws)

static uint64_t eval_jo_expr(const Node *n, uint64_t *e) {
    switch (n->kind) {
    case NK_NUM: return n->k;
    case NK_VAR: return e[n->slot];
    case NK_I32: return I(eval_jo_expr(n->a, e));
    case NK_U32: return U(eval_jo_expr(n->a, e));
    case NK_AND: return (uint64_t)(eval_jo_expr(n->a, e) && eval_jo_expr(n->b, e));
    case NK_OR:  return (uint64_t)(eval_jo_expr(n->a, e) || eval_jo_expr(n->b, e));
    case NK_NOT: return (uint64_t)(!eval_jo_expr(n->a, e));
    case NK_NEG_W: return 0 - eval_jo_expr(n->a, e);
    case NK_NEG_I: return I(0 - eval_jo_expr(n->a, e));
    case NK_NEG_U: return U(0 - eval_jo_expr(n->a, e));
    case NK_INV_W: return ~eval_jo_expr(n->a, e);
    case NK_INV_U: return (uint32_t)~eval_jo_expr(n->a, e);
    case NK_IF: return eval_jo_expr(n->a, e) ? eval_jo_expr(n->b, e) : eval_jo_expr(n->c, e);
    default: break;
    }
    const uint64_t a = eval_jo_expr(n->a, e), b = eval_jo_expr(n->b, e);
    switch (n->kind) {
    case NK_ADD_W: return a + b; case NK_ADD_I: return I(a + b); case NK_ADD_U: return U(a + b);
    case NK_SUB_W: return a - b; case NK_SUB_I: return I(a - b); case NK_SUB_U: return U(a - b);
    case NK_MUL_W: return a * b; case NK_MUL_I: return I(a * b); case NK_MUL_U: return U(a * b);
    case NK_BAND: return a & b; case NK_BXOR: return a ^ b; case NK_BOR: return a | b;
    case NK_SHL_I: return I((uint32_t)a << (b & 31u)); case NK_SHL_U: return U((uint32_t)a << (b & 31u)); case NK_SHL_W: return a << (b & 63u);
    case NK_SHR_I: return I((int32_t)a >> (b & 31u)); case NK_SHR_U: return U((uint32_t)a >> (b & 31u));
    case NK_SHR_L: return (uint64_t)((int64_t)a >> (b & 63u)); case NK_SHR_W: return a >> (b & 63u);
    case NK_LT_S: return (uint64_t)((int64_t)a < (int64_t)b); case NK_LT_U: return (uint64_t)(a < b);
    case NK_LE_S: return (uint64_t)((int64_t)a <= (int64_t)b); case NK_LE_U: return (uint64_t)(a <= b);
    case NK_GT_S: return (uint64_t)((int64_t)a > (int64_t)b); case NK_GT_U: return (uint64_t)(a > b);
    case NK_GE_S: return (uint64_t)((int64_t)a >= (int64_t)b); case NK_GE_U: return (uint64_t)(a >= b);
    case NK_EQ: return (uint64_t)(a == b); case NK_NE: return (uint64_t)(a != b);
    case NK_DIV_I: { const int32_t x = (int32_t)a, y = (int32_t)b; if (!y) nothing(); return (uint64_t)(int64_t)(y == -1 ? (int32_t)(0u - (uint32_t)x) : x / y); }
    case NK_DIV_U: { const uint32_t x = (uint32_t)a, y = (uint32_t)b; if (!y) nothing(); return x / y; }
    case NK_DIV_L: { const int64_t x = (int64_t)a, y = (int64_t)b; if (!y) nothing(); return y == -1 ? 0 - (uint64_t)x : (uint64_t)(x / y); }
    case NK_DIV_W: { if (!b) nothing(); return a / b; }
    case NK_MOD_I: { const int32_t x = (int32_t)a, y = (int32_t)b; if (!y) nothing(); return (uint64_t)(int64_t)(y == -1 ? 0 : x % y); }
    case NK_MOD_U: { const uint32_t x = (uint32_t)a, y = (uint32_t)b; if (!y) nothing(); return x % y; }
    case NK_MOD_L: { const int64_t x = (int64_t)a, y = (int64_t)b; if (!y) nothing(); return y == -1 ? 0 : (uint64_t)(x % y); }
    case NK_MOD_W: { if (!b) nothing(); return a % b; }
    default: return 0;
    }
}

// ---------------------------------------------------------------- a program, read

static unsigned __int128 wide_of(const char *s) { unsigned __int128 v = 0; for (; isdigit((unsigned char)*s); s++) v = v * 10 + (unsigned)(*s - '0'); return v; }
static void read_world(World *w, const J *j) {
    w->name = at(j, "name")->s; w->key = strtoull(at(j, "key")->s, NULL, 10); w->closed = at(j, "closed")->k == J_TRUE; w->nested = at(j, "nested")->k == J_TRUE;
    const J *regs = at(j, "registers"), *fns = at(j, "fns");
    w->regs = regs->len; w->reg = vm_alloc(sizeof *w->reg * (regs->len + 1)); w->fns = fns->len; w->fn = vm_alloc(sizeof *w->fn * (fns->len + 1));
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
        r->off = w->bytes; r->cells = cells; r->dirty_lo = cells; r->dirty_hi = 0;
        w->bytes += cells * (size_t)r->bytes; if ((size_t)r->bytes > most) most = (size_t)r->bytes;
    }
    if (w->bytes % most) die("%s: there is a gap at its end. every byte of a world is a register's", w->name);
    if (w->nested && w->bytes > 4096) die("%s: a nested cursor is 4096 bytes and no more", w->name);
    w->room = (w->bytes + 7u) & ~(size_t)7u;
    w->mem = vm_alloc(w->room + 8u);
    w->shadow = vm_alloc(w->room + 8u);
    for (size_t i = 0; i < fns->len; i++) { Fn *f = &w->fn[i]; f->name = at(fns->v[i], "name")->s; f->world = w; f->args = at(fns->v[i], "args"); f->text = at(fns->v[i], "body"); }
}
static World *world_of(const char *name) { for (size_t i = 0; i < nworlds; i++) if (!strcmp(worlds[i].name, name)) return &worlds[i]; die("%s is not a world that is written here", name); return NULL; }
static void read_law(Law *l, const J *j) {
    const J *given = at(j, "given");
    l->name = at(j, "name")->s; l->world = world_of(at(j, "world")->s); l->given = (int)given->len;
    if (at(j, "named")->k != J_TRUE) die("%s is given in c. the machine does a law that names what it is given, as  law %s(a, b) of %s", l->name, l->name, l->world->name);
    Ctx *c = vm_alloc(sizeof *c);
    c->world = l->world; c->law = l->name;
    for (int i = 0; i < l->given; i++) c->name[c->names++] = (Name){given->v[i]->s, slot(c, 1), I64, 0, NULL};
    l->step = st(c, at(j, "step")); l->back = st(c, at(j, "back"));
    l->fwd_prog = compile_step_prog(l->step, c->top);
    l->back_prog = compile_step_prog(l->back, c->top);
    const int max_r = l->fwd_prog->max_regs > l->back_prog->max_regs ? l->fwd_prog->max_regs : l->back_prog->max_regs;
    l->slots = max_r;
    l->env = vm_alloc(sizeof *l->env * (size_t)(max_r + 1));
}
static void read_steps(Ctx *c, const J *l, Jo **out, size_t *len, const char *journey) {
    Jo *v = vm_alloc(sizeof *v * (l->len + 1)); *out = v; *len = l->len;
    for (size_t i = 0; i < l->len; i++) {
        const J *j = l->v[i]; const char *kind = j->v[0]->s; Jo *o = &v[i];
        if (!strcmp(kind, "go")) {
            o->kind = 0; o->back = j->v[2]->k == J_TRUE; o->n = (int)j->v[3]->len; o->num = vm_alloc(sizeof *o->num * (size_t)(o->n + 1));
            for (o->law = 0; o->law < nlaws && strcmp(laws[o->law].name, j->v[1]->s); o->law++) {}
            if (o->law == nlaws) die("%s: %s is not a law that is written here", journey, j->v[1]->s);
            if (o->n != laws[o->law].given || o->n > FIELDS - 1) die("%s: %s takes %d numbers and is given %d, and an instruction carries seven", journey, j->v[1]->s, laws[o->law].given, o->n);
            for (int k = 0; k < o->n; k++) o->num[k] = to(I64, ex(c, j->v[3]->v[k]));
        } else if (!strcmp(kind, "each")) {
            o->kind = 1; o->count = to(I64, ex(c, j->v[2]));
            const int names = c->names, slots = c->slots; o->slot = slot(c, 1);
            if (*j->v[1]->s) c->name[c->names++] = (Name){j->v[1]->s, o->slot, I64, 0, NULL};
            read_steps(c, j->v[3], &o->body, &o->len, journey); c->names = names; c->slots = slots;
        } else { o->kind = 2; read_steps(c, j->v[1], &o->body, &o->len, journey); }
    }
}
static void read_program(const char *text) {
    const char *why; const J *j = json(text, &why);
    if (!j) die("what the machine was handed is not whole: %s", why);
    const J *w = at(j, "worlds"), *l = at(j, "laws"), *o = at(j, "journeys");
    nworlds = w->len; worlds = vm_alloc(sizeof *worlds * (w->len + 1)); for (size_t i = 0; i < w->len; i++) read_world(&worlds[i], w->v[i]);
    nlaws = l->len; laws = vm_alloc(sizeof *laws * (l->len + 1)); for (size_t i = 0; i < l->len; i++) read_law(&laws[i], l->v[i]);
    njourneys = o->len; journeys = vm_alloc(sizeof *journeys * (o->len + 1));
    for (size_t i = 0; i < o->len; i++) {
        Journey *y = &journeys[i]; y->name = at(o->v[i], "name")->s;
        Ctx *c = vm_alloc(sizeof *c); c->law = y->name;
        read_steps(c, at(o->v[i], "steps"), &y->step, &y->len, y->name); y->slots = c->top;
    }
}

// ---------------------------------------------------------------- a journey, gone on

// one instruction, as the page shows it: the law is done or undone, and the cursor steps the same way the journey is read
static void act(const uint64_t *f) {
    if (f[0] == ROUND) {                         // a round opens where the reading meets it first and closes where it meets it again
        if (f[1] ^ (uint64_t)M.back) { if (M.depth && M.was[--M.depth] != M.cursor.root[0]) M.lost++; }
        else { if (M.depth == DEEP) stop("rounds are %d deep and no deeper", DEEP); M.was[M.depth++] = M.cursor.root[0]; }
        return;
    }
    Law *l = &laws[f[0] >> 1]; const int back = (int)(f[0] & 1u) ^ M.back;
    for (int i = 0; i < l->given; i++) l->env[i] = f[1 + i];
    M.law = l->name;
    vm_run(back ? l->back_prog : l->fwd_prog, l->env);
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
// a journey read from its start, or from its end
static void go(const Jo *v, size_t len, int back, uint64_t *e) {
    for (size_t i = 0; i < len; i++) {
        const Jo *o = &v[back ? len - 1 - i : i];
        if (o->kind == 0) {
            uint64_t given[FIELDS - 1];
            for (int k = 0; k < o->n; k++) given[k] = eval_jo_expr(o->num[k], e);
            hand(o->law << 1 | (uint64_t)o->back, given, o->n);
        } else if (o->kind == 1) {
            const int64_t end = (int64_t)eval_jo_expr(o->count, e);
            if (!back) for (int64_t x = 0; x < end; x++) { e[o->slot] = (uint64_t)x; go(o->body, o->len, 0, e); }
            else for (int64_t x = end; x-- > 0;) { e[o->slot] = (uint64_t)x; go(o->body, o->len, 1, e); }
        } else {
            const uint64_t side = (uint64_t)back; hand(ROUND, &side, 1);
            go(o->body, o->len, back, e);
            const uint64_t other = (uint64_t)(!back); hand(ROUND, &other, 1);
        }
    }
}
static int journey(const Journey *y) {
    for (size_t k = 0; k < nworlds; k++) {
        memset(worlds[k].mem, 0, worlds[k].room);
        memset(worlds[k].shadow, 0, worlds[k].room);
        worlds[k].stand = 0; worlds[k].dirty = 0;
        for (size_t r = 0; r < worlds[k].regs; r++) {
            worlds[k].reg[r].dirty = 0;
            worlds[k].reg[r].dirty_lo = worlds[k].reg[r].cells;
            worlds[k].reg[r].dirty_hi = 0;
        }
    }
    int reaches = 0;
    for (size_t k = 0; k < nworlds; k++) for (size_t i = 0; i < worlds[k].regs; i++) reaches |= worlds[k].reg[i].nest;
    M.nest = reaches ? glean_nest_new() : NULL;
    if (M.nest) glean_nest_bind(&M.token, M.nest);
    memset(&M.cursor, 0, sizeof M.cursor); qr_clear(&M.page);
    M.count = 0; M.lost = M.depth = M.held = 0;
    uint64_t *e = need(sizeof *e * (size_t)(y->slots + 1));
    if (setjmp(M.out)) { fprintf(stderr, "%s: %s\n", y->name, M.why); free(e); if (M.nest) { glean_nest_end(M.nest); M.nest = NULL; } return 1; }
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
        if (worlds[k].dirty) flush_world(&worlds[k]);
        size_t kept = 0; for (size_t i = 0; i < worlds[k].room; i++) kept += !!worlds[k].mem[i];
        if (kept || worlds[k].stand || stand_of(&worlds[k])) ok = 0, fprintf(stderr, "%s: %s kept %zu bytes\n", y->name, worlds[k].name, kept);
    }
    if (M.nest) { if (glean_nest_kept(M.nest)) ok = 0, fprintf(stderr, "%s: the nest kept %" PRIu64 " halves\n", y->name, glean_nest_kept(M.nest)); glean_nest_end(M.nest); M.nest = NULL; }
    printf("%s: %" PRIu64 " instructions, seen %016" PRIx64 ", %s\n", y->name, count, seen, ok ? "returned" : "LOST"); fflush(stdout);
    free(e);
    return !ok;
}

// what glean was handed in the file at `said`, gone on: every journey, or the ones that are named
int glean_goes(const char *said, int names, char **name) {
    const union { uint16_t v; uint8_t b[2]; } little = {1};
    if (!little.b[0]) die("this machine keeps the last byte of a number first, and the worlds of glean are laid the other way");
    char *text = slurp(said, NULL);
    if (!text) die("what the machine was handed can not be read");
    read_program(text);
    if (!njourneys) { fprintf(stderr, "there is no journey in it. a journey is written  journey name { law(numbers) ... }\n"); vm_arena_free(); free(text); return 1; }
    for (int k = 0; k < names; k++) { size_t i = 0; while (i < njourneys && strcmp(journeys[i].name, name[k])) i++; if (i == njourneys) die("%s is not a journey that is written here", name[k]); }
    pbit_init(1, 51);
    int bad = 0;
    for (size_t i = 0; i < njourneys; i++) {
        int asked = !names; for (int k = 0; k < names; k++) asked |= !strcmp(journeys[i].name, name[k]);
        if (asked) bad |= journey(&journeys[i]);
    }
    printf("the machine: %" PRIu64 " words through a bank of %u bytes and a page of %zu, %" PRIu64 " numbers were asked for and %" PRIu64 " of them were wrong\n",
           M.words, (unsigned)pbit_resident_slab_bytes(), sizeof M.page, M.asked, M.wrong);
    vm_arena_free();
    free(text);
    return bad || M.wrong;
}
