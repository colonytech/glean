/* the nest.

   a register of the nest has a place at every address of sixty-four bits. the cursor reaches it and does not hold it, so a
   nested world stays the size of its cursor however far its nest goes. the nest is laid as qbit lays any state: a pair of
   halves at every depth. a half that is nothing is kept nowhere, and equal halves are kept once.

   a register is known by its name. worlds that reach the same nest and write a register of the same name reach the same
   register, so a world need only write the registers its own laws are about.

   glean prints two calls where a law reads or changes a register of the nest. this file says them. define GLEAN_NEST_HERE
   in the one file that holds the nest, and include this file wherever it is used. */
#ifndef GLEAN_NEST_H
#define GLEAN_NEST_H
#include <stddef.h>
#include <stdint.h>

typedef struct glean_nest glean_nest;
glean_nest *glean_nest_new(void);
void glean_nest_end(glean_nest *n);
/* the cursor that reaches this nest. a nest of NULL lets the cursor go */
void glean_nest_bind(const void *cursor, glean_nest *n);
/* what was changed is settled: halves that are nothing are let go and equal halves are kept once. it says the root, which
   is the same number for the same nest whatever was done to reach it, and 0 for a nest that is nothing */
uint64_t glean_nest_settle(glean_nest *n);
/* how many halves are kept, and the bytes they take */
uint64_t glean_nest_kept(const glean_nest *n);
uint64_t glean_nest_bytes(const glean_nest *n);
/* of a settled nest: the halves its registers reach, and the halves they would take if nothing equal were kept once. a
   nest keeps nothing its registers do not reach, so the first is glean_nest_kept */
void glean_nest_measure(glean_nest *n, uint64_t *reached, uint64_t *laid);
/* what glean prints. a place is good until the nest is next settled */
uint64_t glean_nest_get(const void *cursor, uint64_t name, uint64_t at);
uint64_t *glean_nest_put(void *cursor, uint64_t name, uint64_t at);

#ifdef GLEAN_NEST_HERE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GN_WORDS = 8, GN_SHIFT = 3, GN_CHUNK = 4096, GN_DEEP = 61 };  /* a bottom half is three splits laid side by side */
#define GN_BOTTOM (UINT64_C(1) << 63)                                  /* an id with this bit names a bottom half */
typedef struct { uint64_t w[GN_WORDS], hash, link, note; uint32_t refs, fresh; } gn_bottom;
typedef struct { uint64_t lo, hi, hash, link, note; uint32_t refs, fresh; } gn_pair;
typedef struct { uint64_t name, id; unsigned deep, used; } gn_root;
struct glean_nest {
    gn_bottom **bottoms; gn_pair **pairs;
    uint64_t nbottom, npair, free_bottom, free_pair, kept_bottoms, kept_pairs;
    uint64_t *table[2], mask[2], held[2];
    gn_root *reg; uint64_t reg_mask, reg_used;
    uint64_t get_reg, put_reg, get_block, put_block; const uint64_t *get_w; uint64_t *put_w;
};
static struct { const void *cursor; glean_nest *nest; } gn_bound[16];

static void gn_stop(const char *why) { fprintf(stderr, "nest: %s\n", why); abort(); }
static void *gn_more(void *p, size_t bytes) { void *q = realloc(p, bytes); if (!q) gn_stop("this machine holds no more"); return q; }
static gn_bottom *gn_b(const glean_nest *n, uint64_t id) { id &= ~GN_BOTTOM; return &n->bottoms[id / GN_CHUNK][id % GN_CHUNK]; }
static gn_pair *gn_p(const glean_nest *n, uint64_t id) { return &n->pairs[id / GN_CHUNK][id % GN_CHUNK]; }
static uint64_t gn_mix(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }
static uint64_t gn_hash(const glean_nest *n, uint64_t id) { return !id ? 0 : id & GN_BOTTOM ? gn_b(n, id)->hash : gn_p(n, id)->hash; }

static uint64_t gn_new_bottom(glean_nest *n) {
    uint64_t id = n->free_bottom;
    if (id) n->free_bottom = gn_b(n, id)->link;
    else {
        id = ++n->nbottom;
        if (id % GN_CHUNK == 0 || id == 1) {
            n->bottoms = gn_more(n->bottoms, (id / GN_CHUNK + 1) * sizeof *n->bottoms);
            n->bottoms[id / GN_CHUNK] = gn_more(NULL, GN_CHUNK * sizeof(gn_bottom));
        }
    }
    gn_bottom *b = gn_b(n, id); memset(b, 0, sizeof *b); b->refs = 1; b->fresh = 1;
    return id | GN_BOTTOM;
}
static uint64_t gn_new_pair(glean_nest *n, uint64_t lo, uint64_t hi) {
    uint64_t id = n->free_pair;
    if (id) n->free_pair = gn_p(n, id)->link;
    else {
        id = ++n->npair;
        if (id % GN_CHUNK == 0 || id == 1) {
            n->pairs = gn_more(n->pairs, (id / GN_CHUNK + 1) * sizeof *n->pairs);
            n->pairs[id / GN_CHUNK] = gn_more(NULL, GN_CHUNK * sizeof(gn_pair));
        }
    }
    gn_pair *p = gn_p(n, id); memset(p, 0, sizeof *p); p->lo = lo; p->hi = hi; p->refs = 1; p->fresh = 1;
    return id;
}
static void gn_keep(glean_nest *n, uint64_t id) { if (id) { if (id & GN_BOTTOM) gn_b(n, id)->refs++; else gn_p(n, id)->refs++; } }
static void gn_unlink(glean_nest *n, int k, uint64_t hash, uint64_t id) {
    uint64_t *at = &n->table[k][hash & n->mask[k]];
    while (*at != id) at = k ? &gn_p(n, *at)->link : &gn_b(n, *at)->link;
    *at = k ? gn_p(n, id)->link : gn_b(n, id)->link; n->held[k]--;
}
static void gn_drop(glean_nest *n, uint64_t id) {
    if (!id) return;
    if (id & GN_BOTTOM) {
        gn_bottom *b = gn_b(n, id);
        if (--b->refs) return;
        if (!b->fresh) { gn_unlink(n, 0, b->hash, id); n->kept_bottoms--; }
        b->link = n->free_bottom; n->free_bottom = id & ~GN_BOTTOM;
    } else {
        gn_pair *p = gn_p(n, id);
        if (--p->refs) return;
        if (!p->fresh) { gn_unlink(n, 1, p->hash, id); n->kept_pairs--; }
        const uint64_t lo = p->lo, hi = p->hi;
        p->link = n->free_pair; n->free_pair = id;
        gn_drop(n, lo); gn_drop(n, hi);
    }
}
static void gn_room(glean_nest *n, int k) {
    if (n->held[k] < n->mask[k]) return;
    const uint64_t old = n->mask[k] + 1, size = old * 2;
    uint64_t *t = calloc(size, sizeof *t); if (!t) gn_stop("this machine holds no more");
    for (uint64_t i = 0; i < old; i++)
        for (uint64_t id = n->table[k][i], next; id; id = next) {
            uint64_t *link = k ? &gn_p(n, id)->link : &gn_b(n, id)->link; next = *link;
            uint64_t *slot = &t[(k ? gn_p(n, id)->hash : gn_b(n, id)->hash) & (size - 1)];
            *link = *slot; *slot = id;
        }
    free(n->table[k]); n->table[k] = t; n->mask[k] = size - 1;
}
/* the root of the register of this name, made where it is first written */
static gn_root *gn_reg(glean_nest *n, uint64_t name, int make) {
    for (uint64_t i = gn_mix(UINT64_C(0xA4093822299F31D0), name) & n->reg_mask;; i = (i + 1) & n->reg_mask) {
        gn_root *g = &n->reg[i];
        if (g->used && g->name == name) return g;
        if (g->used) continue;
        if (!make) return NULL;
        if ((n->reg_used + 1) * 2 > n->reg_mask + 1) {
            gn_root *old = n->reg; const uint64_t size = n->reg_mask + 1;
            n->reg = calloc(size * 2, sizeof *n->reg); if (!n->reg) gn_stop("this machine holds no more");
            n->reg_mask = size * 2 - 1;
            for (uint64_t k = 0; k < size; k++) if (old[k].used) {
                uint64_t j = gn_mix(UINT64_C(0xA4093822299F31D0), old[k].name) & n->reg_mask;
                while (n->reg[j].used) j = (j + 1) & n->reg_mask;
                n->reg[j] = old[k];
            }
            free(old);
            return gn_reg(n, name, 1);
        }
        g->used = 1; g->name = name; n->reg_used++;
        return g;
    }
}
/* a changed half, settled: nothing where it is nothing, the half already kept where there is an equal one, itself otherwise */
static uint64_t gn_settled(glean_nest *n, uint64_t id) {
    if (!id) return 0;
    if (id & GN_BOTTOM) {
        gn_bottom *b = gn_b(n, id);
        if (!b->fresh) return id;
        uint64_t h = UINT64_C(0x243F6A8885A308D3), any = 0;
        for (int i = 0; i < GN_WORDS; i++) { h = gn_mix(h, b->w[i]); any |= b->w[i]; }
        if (!any) { gn_drop(n, id); return 0; }
        h |= 1;
        for (uint64_t x = n->table[0][h & n->mask[0]]; x; x = gn_b(n, x)->link)
            if (gn_b(n, x)->hash == h && !memcmp(gn_b(n, x)->w, b->w, sizeof b->w)) { gn_drop(n, id); gn_b(n, x)->refs++; return x; }
        gn_room(n, 0);
        b->hash = h; b->fresh = 0; b->link = n->table[0][h & n->mask[0]]; n->table[0][h & n->mask[0]] = id;
        n->held[0]++; n->kept_bottoms++;
        return id;
    }
    gn_pair *p = gn_p(n, id);
    if (!p->fresh) return id;
    p->lo = gn_settled(n, p->lo); p->hi = gn_settled(n, p->hi);
    if (!p->lo && !p->hi) { gn_drop(n, id); return 0; }
    const uint64_t h = gn_mix(gn_mix(UINT64_C(0x13198A2E03707344), gn_hash(n, p->lo)), gn_hash(n, p->hi)) | 1;
    for (uint64_t x = n->table[1][h & n->mask[1]]; x; x = gn_p(n, x)->link)
        if (gn_p(n, x)->lo == p->lo && gn_p(n, x)->hi == p->hi) { gn_drop(n, id); gn_p(n, x)->refs++; return x; }
    gn_room(n, 1);
    p = gn_p(n, id);
    p->hash = h; p->fresh = 0; p->link = n->table[1][h & n->mask[1]]; n->table[1][h & n->mask[1]] = id;
    n->held[1]++; n->kept_pairs++;
    return id;
}

glean_nest *glean_nest_new(void) {
    glean_nest *n = calloc(1, sizeof *n); if (!n) gn_stop("this machine holds no more");
    for (int k = 0; k < 2; k++) { n->table[k] = calloc(1024, sizeof *n->table[k]); n->mask[k] = 1023; if (!n->table[k]) gn_stop("this machine holds no more"); }
    n->reg = calloc(64, sizeof *n->reg); n->reg_mask = 63; if (!n->reg) gn_stop("this machine holds no more");
    return n;
}
void glean_nest_end(glean_nest *n) {
    if (!n) return;
    for (unsigned i = 0; i < 16; i++) if (gn_bound[i].nest == n) gn_bound[i].nest = NULL, gn_bound[i].cursor = NULL;
    for (uint64_t i = 0; i <= n->nbottom / GN_CHUNK && n->bottoms; i++) free(n->bottoms[i]);
    for (uint64_t i = 0; i <= n->npair / GN_CHUNK && n->pairs; i++) free(n->pairs[i]);
    free(n->bottoms); free(n->pairs); free(n->table[0]); free(n->table[1]); free(n->reg); free(n);
}
void glean_nest_bind(const void *cursor, glean_nest *nest) {
    unsigned at = 16;
    for (unsigned i = 0; i < 16; i++) if (gn_bound[i].cursor == cursor) { at = i; break; }
    for (unsigned i = 0; at == 16 && i < 16; i++) if (!gn_bound[i].cursor) at = i;
    if (at == 16) gn_stop("sixteen cursors are bound already");
    gn_bound[at].cursor = nest ? cursor : NULL; gn_bound[at].nest = nest;
}
static glean_nest *gn_of(const void *cursor) {
    for (unsigned i = 0; i < 16; i++) if (gn_bound[i].cursor == cursor) return gn_bound[i].nest;
    gn_stop("this cursor reaches no nest. bind it first"); return NULL;
}
uint64_t glean_nest_settle(glean_nest *n) {
    uint64_t root = 0;
    n->get_w = NULL; n->put_w = NULL;
    for (uint64_t r = 0; r <= n->reg_mask; r++) {
        gn_root *g = &n->reg[r];
        if (!g->used) continue;
        g->id = gn_settled(n, g->id);
        while (g->id && g->deep && !gn_p(n, g->id)->hi) {       /* no higher than its furthest place asks */
            const uint64_t lo = gn_p(n, g->id)->lo; gn_keep(n, lo); gn_drop(n, g->id); g->id = lo; g->deep--;
        }
        if (!g->id) g->deep = 0;
        else root ^= gn_mix(gn_mix(gn_mix(UINT64_C(0x082EFA98EC4E6C89), g->name), g->deep), gn_hash(n, g->id)) | 1;   /* in any order */
    }
    return root;
}
uint64_t glean_nest_kept(const glean_nest *n) { return n->kept_bottoms + n->kept_pairs; }
uint64_t glean_nest_bytes(const glean_nest *n) { return n->kept_bottoms * sizeof(gn_bottom) + n->kept_pairs * sizeof(gn_pair); }

static uint64_t gn_noted(glean_nest *n, uint64_t id, uint64_t *reached) {
    if (!id) return 0;
    if (id & GN_BOTTOM) { gn_bottom *b = gn_b(n, id); if (!b->note) { b->note = 1; ++*reached; } return b->note; }
    gn_pair *p = gn_p(n, id);
    if (!p->note) {
        const uint64_t lo = gn_noted(n, p->lo, reached), hi = gn_noted(n, p->hi, reached);
        p->note = lo + hi < lo || lo + hi + 1 < lo ? UINT64_MAX : lo + hi + 1; ++*reached;
    }
    return p->note;
}
static void gn_unnoted(glean_nest *n, uint64_t id) {
    if (!id) return;
    if (id & GN_BOTTOM) { gn_b(n, id)->note = 0; return; }
    gn_pair *p = gn_p(n, id);
    if (!p->note) return;
    p->note = 0; gn_unnoted(n, p->lo); gn_unnoted(n, p->hi);
}
void glean_nest_measure(glean_nest *n, uint64_t *reached, uint64_t *laid) {
    *reached = 0; *laid = 0;
    for (uint64_t r = 0; r <= n->reg_mask; r++) if (n->reg[r].used) {
        const uint64_t more = gn_noted(n, n->reg[r].id, reached);
        *laid = *laid + more < *laid ? UINT64_MAX : *laid + more;
    }
    for (uint64_t r = 0; r <= n->reg_mask; r++) if (n->reg[r].used) gn_unnoted(n, n->reg[r].id);
}

uint64_t glean_nest_get(const void *cursor, uint64_t reg, uint64_t at) {
    glean_nest *n = gn_of(cursor);
    const uint64_t block = at >> GN_SHIFT;
    if (n->get_w && n->get_reg == reg && n->get_block == block) return n->get_w[at % GN_WORDS];
    const gn_root *g = gn_reg(n, reg, 0);
    if (!g || (g->deep < GN_DEEP && block >> g->deep)) return 0;
    uint64_t id = g->id;
    for (unsigned d = g->deep; d && id; d--) id = (block >> (d - 1)) & 1 ? gn_p(n, id)->hi : gn_p(n, id)->lo;
    if (!id) return 0;
    n->get_reg = reg; n->get_block = block; n->get_w = gn_b(n, id)->w;
    return n->get_w[at % GN_WORDS];
}
uint64_t *glean_nest_put(void *cursor, uint64_t reg, uint64_t at) {
    glean_nest *n = gn_of(cursor);
    const uint64_t block = at >> GN_SHIFT;
    if (n->put_w && n->put_reg == reg && n->put_block == block) return &n->put_w[at % GN_WORDS];
    n->get_w = NULL;
    gn_root *g = gn_reg(n, reg, 1);
    while (g->deep < GN_DEEP && block >> g->deep) {             /* as deep as this place asks */
        if (g->id) g->id = gn_new_pair(n, g->id, 0);
        g->deep++;
    }
    uint64_t *slot = &g->id;
    for (unsigned d = g->deep; d; d--) {
        uint64_t id = *slot;
        if (!id) id = *slot = gn_new_pair(n, 0, 0);
        else if (!gn_p(n, id)->fresh) {
            const uint64_t lo = gn_p(n, id)->lo, hi = gn_p(n, id)->hi;
            gn_keep(n, lo); gn_keep(n, hi);
            const uint64_t mine = gn_new_pair(n, lo, hi);
            gn_drop(n, id); id = *slot = mine;
        }
        slot = (block >> (d - 1)) & 1 ? &gn_p(n, id)->hi : &gn_p(n, id)->lo;
    }
    uint64_t id = *slot;
    if (!id) id = *slot = gn_new_bottom(n);
    else if (!gn_b(n, id)->fresh) {
        const uint64_t mine = gn_new_bottom(n);
        memcpy(gn_b(n, mine)->w, gn_b(n, id)->w, sizeof gn_b(n, id)->w);
        gn_drop(n, id); id = *slot = mine;
    }
    n->put_reg = reg; n->put_block = block; n->put_w = gn_b(n, id)->w;
    return &n->put_w[at % GN_WORDS];
}
#endif
#endif
