#ifndef GLEAN_SAID_BASE
#define GLEAN_SAID_BASE
#ifndef GLEAN_SAID
#define GLEAN_SAID
#endif
#include <stddef.h>
#include <stdint.h>
#if defined(__GNUC__) || defined(__clang__) || defined(__CUDACC__)
#define GLEAN_RESTRICT __restrict__
#else
#define GLEAN_RESTRICT
#endif
#ifdef __CUDACC__
#define GLEAN_HD __host__ __device__
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 6)
#else
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 4)
#endif
#define GLEAN_STAGE_BARRIER() __syncthreads()
#else
#define GLEAN_HD
#define GLEAN_CUDA_LAUNCH_BOUNDS
#define GLEAN_STAGE_BARRIER() ((void)0)
#endif
#ifdef __cplusplus
#ifndef __auto_type
#define __auto_type auto
#endif
#endif
/* with GLEAN_TRUE every number the theorem asks for is looked at, and at the end it says how many were not so */
#ifdef GLEAN_TRUE
#include <stdio.h>
#include <string.h>
#ifdef __CUDACC__
__managed__ static unsigned long long glean_asked, glean_wrong;
#ifdef __CUDA_ARCH__
#define glean_true(c) ((void)(atomicAdd(&glean_asked, 1ULL), atomicAdd(&glean_wrong, (unsigned long long)(!(c)))))
#else
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
#else
static int64_t glean_asked, glean_wrong;
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
static __attribute__((destructor)) void glean_says(void) { fprintf(stderr, "%lld numbers were asked for and %lld of them were wrong\n", (long long)glean_asked, (long long)glean_wrong); }
static inline __attribute__((unused)) uint64_t glean_sum(const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p;
    uint64_t h0 = UINT64_C(1469598103934665603), h1 = UINT64_C(1469598103934665603) ^ UINT64_C(0x9e3779b97f4a7c15);
    uint64_t h2 = UINT64_C(1469598103934665603) ^ UINT64_C(0xbf58476d1ce4e5b9), h3 = UINT64_C(1469598103934665603) ^ UINT64_C(0x94d049bb133111eb);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, b + i, 8); memcpy(&w1, b + i + 8, 8); memcpy(&w2, b + i + 16, 8); memcpy(&w3, b + i + 24, 8);
        h0 = (h0 ^ w0) * UINT64_C(1099511628211); h1 = (h1 ^ w1) * UINT64_C(1099511628211);
        h2 = (h2 ^ w2) * UINT64_C(1099511628211); h3 = (h3 ^ w3) * UINT64_C(1099511628211);
    }
    uint64_t h = (h0 ^ (h1 * UINT64_C(0x9e3779b97f4a7c15))) ^ (h2 * UINT64_C(0xbf58476d1ce4e5b9)) ^ (h3 * UINT64_C(0x94d049bb133111eb));
    for (; i < n; i++) h = (h ^ b[i]) * UINT64_C(1099511628211);
    return h;
}
#else
#define glean_true(c) ((void)0)
#endif
/* v + e in the m numbers from lo on, for a v that is one of them */
static inline __attribute__((unused)) GLEAN_HD int32_t glean_round(int32_t v, int64_t e, int32_t lo, int32_t m) {
    int64_t s = (int64_t)v + (e % (int64_t)m);
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
#define GLEAN_SWAP(T, a, b) do { const T s_ = (a); (a) = (b); (b) = s_; } while (0)
#endif
#ifndef GLEAN_SAID_WHOLE64
#define GLEAN_SAID_WHOLE64
/* pure-integer 64-bit exact intrinsics (0-float, 0-FMA, 0-libm, hardware __umul64hi on CUDA, __uint128_t on 64-bit CPU, exact 32-bit split on wasm32) */
static inline __attribute__((unused)) GLEAN_HD int64_t glean_addl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_subl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mull(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_shll(int64_t a, int64_t s) { return (int64_t)((uint64_t)a << (s & 63)); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_shrl(int64_t a, int64_t s) { return (int64_t)((uint64_t)a >> (s & 63)); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mulhi64(int64_t a, int64_t b) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
#if defined(__CUDA_ARCH__)
    return (int64_t)__umul64hi(ua, ub);
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__)
    return (int64_t)(((unsigned __int128)ua * (unsigned __int128)ub) >> 64);
#else
    const uint64_t a0 = (uint32_t)ua, a1 = ua >> 32, b0 = (uint32_t)ub, b1 = ub >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    return (int64_t)(p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32));
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mod_add(int64_t a, int64_t b, int64_t m) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b, um = (uint64_t)m;
    const uint64_t wrap = (uint64_t)(ua >= (um - ub));
    return (int64_t)(ua + ub - (um & (UINT64_C(0) - wrap)));
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mod_sub(int64_t a, int64_t b, int64_t m) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b, um = (uint64_t)m;
    const uint64_t borrow = (uint64_t)(ua < ub);
    return (int64_t)(ua - ub + (um & (UINT64_C(0) - borrow)));
}
#endif
static inline __attribute__((unused)) GLEAN_HD int64_t gm_rol(int64_t x, int64_t r) { return glean_shll(x, r) ^ glean_shrl(x, (32 - r)); }
static inline __attribute__((unused)) GLEAN_HD int64_t gm_ror(int64_t x, int64_t r) { return glean_shrl(x, r) ^ glean_shll(x, (32 - r)); }
typedef struct r110_gimli_world {
    uint32_t s[12];
} r110_gimli_world;
_Static_assert(sizeof(r110_gimli_world) == sizeof(uint32_t) * (12), "every byte is a register's");
static inline __attribute__((unused)) GLEAN_HD void gimli_sp_col(r110_gimli_world *w, int64_t c) {
    {
        uint32_t t_0 = 0;
        uint32_t t_1 = 0;
        uint32_t t_2 = 0;
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)(gm_rol(w->s[(c & 3)], 24)));
        w->s[(c & 3)] = (uint32_t)((uint32_t)w->s[(c & 3)] ^ (uint32_t)(gm_ror(t_0, 24)));
        GLEAN_SWAP(uint32_t, w->s[(c & 3)], t_0);
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)(gm_rol(w->s[(4 + (c & 3))], 9)));
        w->s[(4 + (c & 3))] = (uint32_t)((uint32_t)w->s[(4 + (c & 3))] ^ (uint32_t)(gm_ror(t_1, 9)));
        GLEAN_SWAP(uint32_t, w->s[(4 + (c & 3))], t_1);
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)(((w->s[(c & 3)] ^ glean_shll(w->s[(8 + (c & 3))], 1)) ^ glean_shll((w->s[(4 + (c & 3))] & w->s[(8 + (c & 3))]), 2))));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)(((w->s[(4 + (c & 3))] ^ w->s[(c & 3)]) ^ glean_shll((w->s[(c & 3)] | w->s[(8 + (c & 3))]), 1))));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)(((w->s[(8 + (c & 3))] ^ w->s[(4 + (c & 3))]) ^ glean_shll((w->s[(c & 3)] & w->s[(4 + (c & 3))]), 3))));
        GLEAN_SWAP(uint32_t, w->s[(c & 3)], t_0);
        GLEAN_SWAP(uint32_t, w->s[(4 + (c & 3))], t_1);
        GLEAN_SWAP(uint32_t, w->s[(8 + (c & 3))], t_2);
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & INT64_C(2147483648))));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & INT64_C(2147483648))));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & INT64_C(2147483648))));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1073741824)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1073741824)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1073741824)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 536870912)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 536870912)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 536870912)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 268435456)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 268435456)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 268435456)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 134217728)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 134217728)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 134217728)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 67108864)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 67108864)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 67108864)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 33554432)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 33554432)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 33554432)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 16777216)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 16777216)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 16777216)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 8388608)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 8388608)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 8388608)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 4194304)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 4194304)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 4194304)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 2097152)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 2097152)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 2097152)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1048576)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1048576)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1048576)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 524288)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 524288)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 524288)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 262144)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 262144)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 262144)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 131072)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 131072)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 131072)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 65536)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 65536)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 65536)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 32768)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 32768)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 32768)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 16384)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 16384)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 16384)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 8192)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 8192)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 8192)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 4096)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 4096)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 4096)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 2048)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 2048)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 2048)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1024)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1024)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1024)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 512)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 512)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 512)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 256)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 256)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 256)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 128)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 128)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 128)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 64)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 64)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 64)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 32)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 32)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 32)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 16)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 16)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 16)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 8)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 8)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 8)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 4)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 4)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 4)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 2)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 2)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 2)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1)));
        glean_true(t_0 == 0);
        glean_true(t_1 == 0);
        glean_true(t_2 == 0);
    }
}
static inline __attribute__((unused)) GLEAN_HD void gimli_sp_col_back(r110_gimli_world *w, int64_t c) {
    {
        uint32_t t_0 = 0;
        uint32_t t_1 = 0;
        uint32_t t_2 = 0;
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 2)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 2)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 2)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 4)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 4)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 4)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 8)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 8)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 8)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 16)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 16)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 16)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 32)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 32)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 32)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 64)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 64)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 64)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 128)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 128)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 128)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 256)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 256)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 256)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 512)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 512)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 512)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1024)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1024)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1024)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 2048)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 2048)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 2048)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 4096)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 4096)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 4096)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 8192)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 8192)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 8192)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 16384)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 16384)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 16384)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 32768)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 32768)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 32768)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 65536)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 65536)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 65536)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 131072)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 131072)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 131072)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 262144)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 262144)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 262144)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 524288)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 524288)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 524288)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1048576)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1048576)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1048576)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 2097152)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 2097152)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 2097152)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 4194304)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 4194304)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 4194304)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 8388608)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 8388608)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 8388608)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 16777216)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 16777216)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 16777216)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 33554432)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 33554432)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 33554432)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 67108864)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 67108864)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 67108864)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 134217728)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 134217728)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 134217728)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 268435456)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 268435456)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 268435456)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 536870912)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 536870912)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 536870912)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & 1073741824)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & 1073741824)));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & 1073741824)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)((((w->s[(8 + (c & 3))] ^ glean_shll(t_2, 1)) ^ glean_shll((t_1 & t_2), 2)) & INT64_C(2147483648))));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)((((w->s[(4 + (c & 3))] ^ t_0) ^ glean_shll((t_0 | t_2), 1)) & INT64_C(2147483648))));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)((((w->s[(c & 3)] ^ t_1) ^ glean_shll((t_0 & t_1), 3)) & INT64_C(2147483648))));
        GLEAN_SWAP(uint32_t, w->s[(8 + (c & 3))], t_2);
        GLEAN_SWAP(uint32_t, w->s[(4 + (c & 3))], t_1);
        GLEAN_SWAP(uint32_t, w->s[(c & 3)], t_0);
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)(((w->s[(8 + (c & 3))] ^ w->s[(4 + (c & 3))]) ^ glean_shll((w->s[(c & 3)] & w->s[(4 + (c & 3))]), 3))));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)(((w->s[(4 + (c & 3))] ^ w->s[(c & 3)]) ^ glean_shll((w->s[(c & 3)] | w->s[(8 + (c & 3))]), 1))));
        t_2 = (uint32_t)((uint32_t)t_2 ^ (uint32_t)(((w->s[(c & 3)] ^ glean_shll(w->s[(8 + (c & 3))], 1)) ^ glean_shll((w->s[(4 + (c & 3))] & w->s[(8 + (c & 3))]), 2))));
        GLEAN_SWAP(uint32_t, w->s[(4 + (c & 3))], t_1);
        w->s[(4 + (c & 3))] = (uint32_t)((uint32_t)w->s[(4 + (c & 3))] ^ (uint32_t)(gm_ror(t_1, 9)));
        t_1 = (uint32_t)((uint32_t)t_1 ^ (uint32_t)(gm_rol(w->s[(4 + (c & 3))], 9)));
        GLEAN_SWAP(uint32_t, w->s[(c & 3)], t_0);
        w->s[(c & 3)] = (uint32_t)((uint32_t)w->s[(c & 3)] ^ (uint32_t)(gm_ror(t_0, 24)));
        t_0 = (uint32_t)((uint32_t)t_0 ^ (uint32_t)(gm_rol(w->s[(c & 3)], 24)));
        glean_true(t_0 == 0);
        glean_true(t_1 == 0);
        glean_true(t_2 == 0);
    }
}
static inline __attribute__((unused)) GLEAN_HD void gimli_small_swap_rc(r110_gimli_world *w, int64_t rc_val) {
    GLEAN_SWAP(uint32_t, w->s[0], w->s[1]);
    GLEAN_SWAP(uint32_t, w->s[2], w->s[3]);
    w->s[0] = (uint32_t)((uint32_t)w->s[0] ^ (uint32_t)(rc_val));
}
static inline __attribute__((unused)) GLEAN_HD void gimli_small_swap_rc_back(r110_gimli_world *w, int64_t rc_val) {
    w->s[0] = (uint32_t)((uint32_t)w->s[0] ^ (uint32_t)(rc_val));
    GLEAN_SWAP(uint32_t, w->s[2], w->s[3]);
    GLEAN_SWAP(uint32_t, w->s[0], w->s[1]);
}
static inline __attribute__((unused)) GLEAN_HD void gimli_big_swap(r110_gimli_world *w) {
    GLEAN_SWAP(uint32_t, w->s[0], w->s[2]);
    GLEAN_SWAP(uint32_t, w->s[1], w->s[3]);
}
static inline __attribute__((unused)) GLEAN_HD void gimli_big_swap_back(r110_gimli_world *w) {
    GLEAN_SWAP(uint32_t, w->s[1], w->s[3]);
    GLEAN_SWAP(uint32_t, w->s[0], w->s[2]);
}
