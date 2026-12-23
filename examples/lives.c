/* 2,000 throws of 64 balls, 200 dates each with friction in every one. what is carried from throw to throw is how far they came */
#include <stdint.h>
static inline uint32_t mixed(uint32_t h) { h ^= h >> 15; h *= 0x2C1B3C6Du; h ^= h >> 12; h *= 0x297A2D39u; return h ^ h >> 15; }
static inline int32_t gust(int32_t i, int32_t n, int32_t t) { return (int32_t)(mixed((uint32_t)(i * 7919 + n * 104729 + t)) & 127u) - 64; }
static inline int32_t pace(int32_t i, int32_t n) { return 4000 + (int32_t)(mixed((uint32_t)(i + n * 64)) & 4095u); }
#include "lives.inc"
#include "digest.h"
static lives w;
int main(void) {
    const uint64_t first = digest(&w, sizeof w);
    for (int n = 0; n < 2000; n++) thrown(&w, n);
    const uint64_t far = digest(&w, sizeof w);
    int empty = 1;
    for (int i = 0; i < 64; i++) empty &= !w.heat[i] && !w.x[i] && !w.v[i] && w.far[i] > 0;
    for (int n = 2000; n-- > 0;) thrown_back(&w, n);
    return says(far, first, digest(&w, sizeof w)) || !empty;
}
