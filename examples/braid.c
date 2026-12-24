/* braid.c: the braid of braid.lean.
 *
 * 4,096 threads of three places are braided one of two ways: on every strand the three say nothing together, or they say one.
 * the first two places are walsh words, so on every thread any one place holds thirty-two ones and any two places show each
 * of their four pairs sixteen times, whichever way it was braided: from one place or from two there is nothing to tell.
 * the relation is then brought to the third place, to the first and to the second. each time that one place reads the way the
 * thread was braided on all sixty-four strands, and the way back gives the places as they were. last it is read on a borrowed
 * wire: the answer is written down, the three places have not moved, and the wire is nothing again. */
#include <stdio.h>
#include <string.h>
#include "braid.inc"

static braid w, was;
static uint64_t walsh(int m) { uint64_t v = 0; for (int j = 0; j < 64; j++) v |= (uint64_t)__builtin_parity((unsigned)(m & j)) << j; return v; }
static int ones(uint64_t v) { return __builtin_popcountll(v); }
/* the sixteen counts one thread shows of its places taken one and two at a time */
static void seen(const braid *b, int k, int *c) {
    const uint64_t p[3] = { b->r[k], b->s[k], b->z[k] };
    int n = 0;
    for (int i = 0; i < 3; i++) c[n++] = ones(p[i]);
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) for (int q = 0; q < 4; q++) c[n++] = ones((q & 1 ? p[i] : ~p[i]) & (q & 2 ? p[j] : ~p[j]));
}
int main(void) {
    int ok = 1, counts[2][4096][15];
    uint64_t h = 1469598103934665603u;
    for (int b = 0; b < 2; b++) {
        const uint64_t all = b ? ~UINT64_C(0) : 0;
        memset(&w, 0, sizeof w);
        for (int k = 0; k < 4096; k++) {
            const int a = 1 + k % 63, c = 1 + (a - 1 + 1 + k / 63 % 62) % 63;
            w.r[k] = walsh(a); w.s[k] = walsh(c); w.z[k] = w.r[k] ^ w.s[k] ^ all;
            seen(&w, k, counts[b][k]);
        }
        was = w;
        onto_z(&w); for (int k = 0; k < 4096; k++) ok &= w.z[k] == all && w.r[k] == was.r[k] && w.s[k] == was.s[k];
        onto_z_back(&w); ok &= !memcmp(&w, &was, sizeof w);
        onto_r(&w); for (int k = 0; k < 4096; k++) ok &= w.r[k] == all;
        onto_r_back(&w); ok &= !memcmp(&w, &was, sizeof w);
        onto_s(&w); for (int k = 0; k < 4096; k++) ok &= w.s[k] == all;
        onto_s_back(&w); ok &= !memcmp(&w, &was, sizeof w);
        reads(&w);
        for (int k = 0; k < 4096; k++) ok &= w.said[k] == all;
        ok &= !memcmp(w.r, was.r, sizeof w.r) && !memcmp(w.s, was.s, sizeof w.s) && !memcmp(w.z, was.z, sizeof w.z);
        for (size_t i = 0; i < sizeof w; i++) h = (h ^ ((const unsigned char *)&w)[i]) * 1099511628211u;
        reads_back(&w); ok &= !memcmp(&w, &was, sizeof w);
    }
    for (int k = 0; k < 4096; k++) {
        ok &= !memcmp(counts[0][k], counts[1][k], sizeof counts[0][k]);
        for (int i = 0; i < 15; i++) ok &= counts[0][k][i] == (i < 3 ? 32 : 16);
    }
    printf("%zu bytes, 4096 threads braided two ways, one place or two tell nothing, any one place of three tells all, %016llx, %s\n", sizeof w, (unsigned long long)h, ok ? "returned" : "FAILED");
    return !ok;
}
