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
static inline __attribute__((unused)) GLEAN_HD int64_t xd_rol(int64_t x, int64_t r) { const int64_t _glean_c0 = x & INT64_C(4294967295); return (glean_shll(_glean_c0, r) ^ glean_shrl(_glean_c0, (32 - r))) & INT64_C(4294967295); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_ror(int64_t x, int64_t r) { const int64_t _glean_c0 = x & INT64_C(4294967295); return (glean_shrl(_glean_c0, r) ^ glean_shll(_glean_c0, (32 - r))) & INT64_C(4294967295); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_e(int64_t x) { return xd_rol(x, 5) ^ xd_rol(x, 14); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_t8(int64_t x) { return (x ^ xd_rol(x, 8)) ^ xd_rol(x, 16); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_t4(int64_t x) { return (x ^ xd_rol(x, 20)) ^ xd_rol(x, 24); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_lane(int64_t x) { return xd_t4(xd_t8(xd_rol(x, 16))); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_t2(int64_t x, int64_t x2) { return (x ^ xd_rol(x2, 10)) ^ xd_rol(x2, 28); }
static inline __attribute__((unused)) GLEAN_HD int64_t xd_t1(int64_t u, int64_t u1) { return (u ^ xd_rol(u1, 5)) ^ xd_rol(u1, 14); }
typedef struct r107_xoodoo_world_shared {
    uint32_t rc[16];
} r107_xoodoo_world_shared;
_Static_assert(sizeof(r107_xoodoo_world_shared) == sizeof(uint32_t) * (16), "every byte is a shared register's");
typedef struct r107_xoodoo_world {
    uint32_t a[12];
} r107_xoodoo_world;
_Static_assert(sizeof(r107_xoodoo_world) == sizeof(uint32_t) * (12), "every byte is a register's");
static inline __attribute__((unused)) GLEAN_HD void xoodoo_round(r107_xoodoo_world *GLEAN_RESTRICT w, const r107_xoodoo_world_shared *GLEAN_RESTRICT sh, int64_t r) {
    (void)sh;
    {
        uint32_t p_0 = 0;
        uint32_t p_1 = 0;
        uint32_t p_2 = 0;
        uint32_t p_3 = 0;
        {
            uint32_t q_0 = 0;
            uint32_t q_1 = 0;
            uint32_t q_2 = 0;
            uint32_t q_3 = 0;
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(((w->a[0] ^ w->a[4]) ^ w->a[8])));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(((w->a[1] ^ w->a[5]) ^ w->a[9])));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(((w->a[2] ^ w->a[6]) ^ w->a[10])));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(((w->a[3] ^ w->a[7]) ^ w->a[11])));
            w->a[0] = (uint32_t)((uint32_t)w->a[0] ^ (uint32_t)(xd_e(p_3)));
            w->a[4] = (uint32_t)((uint32_t)w->a[4] ^ (uint32_t)(xd_e(p_3)));
            w->a[8] = (uint32_t)((uint32_t)w->a[8] ^ (uint32_t)(xd_e(p_3)));
            w->a[1] = (uint32_t)((uint32_t)w->a[1] ^ (uint32_t)(xd_e(p_0)));
            w->a[5] = (uint32_t)((uint32_t)w->a[5] ^ (uint32_t)(xd_e(p_0)));
            w->a[9] = (uint32_t)((uint32_t)w->a[9] ^ (uint32_t)(xd_e(p_0)));
            w->a[2] = (uint32_t)((uint32_t)w->a[2] ^ (uint32_t)(xd_e(p_1)));
            w->a[6] = (uint32_t)((uint32_t)w->a[6] ^ (uint32_t)(xd_e(p_1)));
            w->a[10] = (uint32_t)((uint32_t)w->a[10] ^ (uint32_t)(xd_e(p_1)));
            w->a[3] = (uint32_t)((uint32_t)w->a[3] ^ (uint32_t)(xd_e(p_2)));
            w->a[7] = (uint32_t)((uint32_t)w->a[7] ^ (uint32_t)(xd_e(p_2)));
            w->a[11] = (uint32_t)((uint32_t)w->a[11] ^ (uint32_t)(xd_e(p_2)));
            q_0 = (uint32_t)((uint32_t)q_0 ^ (uint32_t)(xd_lane(((w->a[0] ^ w->a[4]) ^ w->a[8]))));
            q_1 = (uint32_t)((uint32_t)q_1 ^ (uint32_t)(xd_lane(((w->a[1] ^ w->a[5]) ^ w->a[9]))));
            q_2 = (uint32_t)((uint32_t)q_2 ^ (uint32_t)(xd_lane(((w->a[2] ^ w->a[6]) ^ w->a[10]))));
            q_3 = (uint32_t)((uint32_t)q_3 ^ (uint32_t)(xd_lane(((w->a[3] ^ w->a[7]) ^ w->a[11]))));
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_t1(xd_t2(q_0, q_2), xd_t2(q_3, q_1))));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_t1(xd_t2(q_1, q_3), xd_t2(q_0, q_2))));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_t1(xd_t2(q_2, q_0), xd_t2(q_1, q_3))));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_t1(xd_t2(q_3, q_1), xd_t2(q_2, q_0))));
            q_0 = (uint32_t)((uint32_t)q_0 ^ (uint32_t)(xd_lane(((w->a[0] ^ w->a[4]) ^ w->a[8]))));
            q_1 = (uint32_t)((uint32_t)q_1 ^ (uint32_t)(xd_lane(((w->a[1] ^ w->a[5]) ^ w->a[9]))));
            q_2 = (uint32_t)((uint32_t)q_2 ^ (uint32_t)(xd_lane(((w->a[2] ^ w->a[6]) ^ w->a[10]))));
            q_3 = (uint32_t)((uint32_t)q_3 ^ (uint32_t)(xd_lane(((w->a[3] ^ w->a[7]) ^ w->a[11]))));
            GLEAN_SWAP(uint32_t, w->a[7], w->a[6]);
            GLEAN_SWAP(uint32_t, w->a[6], w->a[5]);
            GLEAN_SWAP(uint32_t, w->a[5], w->a[4]);
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_rol(w->a[8], 11)));
            w->a[8] = (uint32_t)((uint32_t)w->a[8] ^ (uint32_t)(xd_ror(p_0, 11)));
            GLEAN_SWAP(uint32_t, w->a[8], p_0);
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_rol(w->a[9], 11)));
            w->a[9] = (uint32_t)((uint32_t)w->a[9] ^ (uint32_t)(xd_ror(p_1, 11)));
            GLEAN_SWAP(uint32_t, w->a[9], p_1);
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_rol(w->a[10], 11)));
            w->a[10] = (uint32_t)((uint32_t)w->a[10] ^ (uint32_t)(xd_ror(p_2, 11)));
            GLEAN_SWAP(uint32_t, w->a[10], p_2);
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_rol(w->a[11], 11)));
            w->a[11] = (uint32_t)((uint32_t)w->a[11] ^ (uint32_t)(xd_ror(p_3, 11)));
            GLEAN_SWAP(uint32_t, w->a[11], p_3);
            w->a[0] = (uint32_t)((uint32_t)w->a[0] ^ (uint32_t)(sh->rc[(r & 15)]));
            {
                uint32_t b_0 = 0;
                uint32_t b_1 = 0;
                uint32_t b_2 = 0;
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[0] ^ ((~w->a[4]) & w->a[8]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[4] ^ ((~w->a[8]) & w->a[0]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[8] ^ ((~w->a[0]) & w->a[4]))));
                GLEAN_SWAP(uint32_t, w->a[0], b_0);
                GLEAN_SWAP(uint32_t, w->a[4], b_1);
                GLEAN_SWAP(uint32_t, w->a[8], b_2);
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[0] ^ ((~w->a[4]) & w->a[8]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[4] ^ ((~w->a[8]) & w->a[0]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[8] ^ ((~w->a[0]) & w->a[4]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[1] ^ ((~w->a[5]) & w->a[9]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[5] ^ ((~w->a[9]) & w->a[1]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[9] ^ ((~w->a[1]) & w->a[5]))));
                GLEAN_SWAP(uint32_t, w->a[1], b_0);
                GLEAN_SWAP(uint32_t, w->a[5], b_1);
                GLEAN_SWAP(uint32_t, w->a[9], b_2);
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[1] ^ ((~w->a[5]) & w->a[9]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[5] ^ ((~w->a[9]) & w->a[1]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[9] ^ ((~w->a[1]) & w->a[5]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[2] ^ ((~w->a[6]) & w->a[10]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[6] ^ ((~w->a[10]) & w->a[2]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[10] ^ ((~w->a[2]) & w->a[6]))));
                GLEAN_SWAP(uint32_t, w->a[2], b_0);
                GLEAN_SWAP(uint32_t, w->a[6], b_1);
                GLEAN_SWAP(uint32_t, w->a[10], b_2);
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[2] ^ ((~w->a[6]) & w->a[10]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[6] ^ ((~w->a[10]) & w->a[2]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[10] ^ ((~w->a[2]) & w->a[6]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[3] ^ ((~w->a[7]) & w->a[11]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[7] ^ ((~w->a[11]) & w->a[3]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[11] ^ ((~w->a[3]) & w->a[7]))));
                GLEAN_SWAP(uint32_t, w->a[3], b_0);
                GLEAN_SWAP(uint32_t, w->a[7], b_1);
                GLEAN_SWAP(uint32_t, w->a[11], b_2);
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[3] ^ ((~w->a[7]) & w->a[11]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[7] ^ ((~w->a[11]) & w->a[3]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[11] ^ ((~w->a[3]) & w->a[7]))));
                glean_true(b_0 == 0);
                glean_true(b_1 == 0);
                glean_true(b_2 == 0);
            }
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_rol(w->a[4], 1)));
            w->a[4] = (uint32_t)((uint32_t)w->a[4] ^ (uint32_t)(xd_ror(p_0, 1)));
            GLEAN_SWAP(uint32_t, w->a[4], p_0);
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_rol(w->a[5], 1)));
            w->a[5] = (uint32_t)((uint32_t)w->a[5] ^ (uint32_t)(xd_ror(p_1, 1)));
            GLEAN_SWAP(uint32_t, w->a[5], p_1);
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_rol(w->a[6], 1)));
            w->a[6] = (uint32_t)((uint32_t)w->a[6] ^ (uint32_t)(xd_ror(p_2, 1)));
            GLEAN_SWAP(uint32_t, w->a[6], p_2);
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_rol(w->a[7], 1)));
            w->a[7] = (uint32_t)((uint32_t)w->a[7] ^ (uint32_t)(xd_ror(p_3, 1)));
            GLEAN_SWAP(uint32_t, w->a[7], p_3);
            GLEAN_SWAP(uint32_t, w->a[8], w->a[10]);
            GLEAN_SWAP(uint32_t, w->a[9], w->a[11]);
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_rol(w->a[8], 8)));
            w->a[8] = (uint32_t)((uint32_t)w->a[8] ^ (uint32_t)(xd_ror(p_0, 8)));
            GLEAN_SWAP(uint32_t, w->a[8], p_0);
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_rol(w->a[9], 8)));
            w->a[9] = (uint32_t)((uint32_t)w->a[9] ^ (uint32_t)(xd_ror(p_1, 8)));
            GLEAN_SWAP(uint32_t, w->a[9], p_1);
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_rol(w->a[10], 8)));
            w->a[10] = (uint32_t)((uint32_t)w->a[10] ^ (uint32_t)(xd_ror(p_2, 8)));
            GLEAN_SWAP(uint32_t, w->a[10], p_2);
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_rol(w->a[11], 8)));
            w->a[11] = (uint32_t)((uint32_t)w->a[11] ^ (uint32_t)(xd_ror(p_3, 8)));
            GLEAN_SWAP(uint32_t, w->a[11], p_3);
            glean_true(q_0 == 0);
            glean_true(q_1 == 0);
            glean_true(q_2 == 0);
            glean_true(q_3 == 0);
        }
        glean_true(p_0 == 0);
        glean_true(p_1 == 0);
        glean_true(p_2 == 0);
        glean_true(p_3 == 0);
    }
}
static inline __attribute__((unused)) GLEAN_HD void xoodoo_round_back(r107_xoodoo_world *GLEAN_RESTRICT w, const r107_xoodoo_world_shared *GLEAN_RESTRICT sh, int64_t r) {
    (void)sh;
    {
        uint32_t p_0 = 0;
        uint32_t p_1 = 0;
        uint32_t p_2 = 0;
        uint32_t p_3 = 0;
        {
            uint32_t q_0 = 0;
            uint32_t q_1 = 0;
            uint32_t q_2 = 0;
            uint32_t q_3 = 0;
            GLEAN_SWAP(uint32_t, w->a[11], p_3);
            w->a[11] = (uint32_t)((uint32_t)w->a[11] ^ (uint32_t)(xd_ror(p_3, 8)));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_rol(w->a[11], 8)));
            GLEAN_SWAP(uint32_t, w->a[10], p_2);
            w->a[10] = (uint32_t)((uint32_t)w->a[10] ^ (uint32_t)(xd_ror(p_2, 8)));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_rol(w->a[10], 8)));
            GLEAN_SWAP(uint32_t, w->a[9], p_1);
            w->a[9] = (uint32_t)((uint32_t)w->a[9] ^ (uint32_t)(xd_ror(p_1, 8)));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_rol(w->a[9], 8)));
            GLEAN_SWAP(uint32_t, w->a[8], p_0);
            w->a[8] = (uint32_t)((uint32_t)w->a[8] ^ (uint32_t)(xd_ror(p_0, 8)));
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_rol(w->a[8], 8)));
            GLEAN_SWAP(uint32_t, w->a[9], w->a[11]);
            GLEAN_SWAP(uint32_t, w->a[8], w->a[10]);
            GLEAN_SWAP(uint32_t, w->a[7], p_3);
            w->a[7] = (uint32_t)((uint32_t)w->a[7] ^ (uint32_t)(xd_ror(p_3, 1)));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_rol(w->a[7], 1)));
            GLEAN_SWAP(uint32_t, w->a[6], p_2);
            w->a[6] = (uint32_t)((uint32_t)w->a[6] ^ (uint32_t)(xd_ror(p_2, 1)));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_rol(w->a[6], 1)));
            GLEAN_SWAP(uint32_t, w->a[5], p_1);
            w->a[5] = (uint32_t)((uint32_t)w->a[5] ^ (uint32_t)(xd_ror(p_1, 1)));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_rol(w->a[5], 1)));
            GLEAN_SWAP(uint32_t, w->a[4], p_0);
            w->a[4] = (uint32_t)((uint32_t)w->a[4] ^ (uint32_t)(xd_ror(p_0, 1)));
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_rol(w->a[4], 1)));
            {
                uint32_t b_0 = 0;
                uint32_t b_1 = 0;
                uint32_t b_2 = 0;
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[11] ^ ((~w->a[3]) & w->a[7]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[7] ^ ((~w->a[11]) & w->a[3]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[3] ^ ((~w->a[7]) & w->a[11]))));
                GLEAN_SWAP(uint32_t, w->a[11], b_2);
                GLEAN_SWAP(uint32_t, w->a[7], b_1);
                GLEAN_SWAP(uint32_t, w->a[3], b_0);
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[11] ^ ((~w->a[3]) & w->a[7]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[7] ^ ((~w->a[11]) & w->a[3]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[3] ^ ((~w->a[7]) & w->a[11]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[10] ^ ((~w->a[2]) & w->a[6]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[6] ^ ((~w->a[10]) & w->a[2]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[2] ^ ((~w->a[6]) & w->a[10]))));
                GLEAN_SWAP(uint32_t, w->a[10], b_2);
                GLEAN_SWAP(uint32_t, w->a[6], b_1);
                GLEAN_SWAP(uint32_t, w->a[2], b_0);
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[10] ^ ((~w->a[2]) & w->a[6]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[6] ^ ((~w->a[10]) & w->a[2]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[2] ^ ((~w->a[6]) & w->a[10]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[9] ^ ((~w->a[1]) & w->a[5]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[5] ^ ((~w->a[9]) & w->a[1]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[1] ^ ((~w->a[5]) & w->a[9]))));
                GLEAN_SWAP(uint32_t, w->a[9], b_2);
                GLEAN_SWAP(uint32_t, w->a[5], b_1);
                GLEAN_SWAP(uint32_t, w->a[1], b_0);
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[9] ^ ((~w->a[1]) & w->a[5]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[5] ^ ((~w->a[9]) & w->a[1]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[1] ^ ((~w->a[5]) & w->a[9]))));
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[8] ^ ((~w->a[0]) & w->a[4]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[4] ^ ((~w->a[8]) & w->a[0]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[0] ^ ((~w->a[4]) & w->a[8]))));
                GLEAN_SWAP(uint32_t, w->a[8], b_2);
                GLEAN_SWAP(uint32_t, w->a[4], b_1);
                GLEAN_SWAP(uint32_t, w->a[0], b_0);
                b_2 = (uint32_t)((uint32_t)b_2 ^ (uint32_t)((w->a[8] ^ ((~w->a[0]) & w->a[4]))));
                b_1 = (uint32_t)((uint32_t)b_1 ^ (uint32_t)((w->a[4] ^ ((~w->a[8]) & w->a[0]))));
                b_0 = (uint32_t)((uint32_t)b_0 ^ (uint32_t)((w->a[0] ^ ((~w->a[4]) & w->a[8]))));
                glean_true(b_0 == 0);
                glean_true(b_1 == 0);
                glean_true(b_2 == 0);
            }
            w->a[0] = (uint32_t)((uint32_t)w->a[0] ^ (uint32_t)(sh->rc[(r & 15)]));
            GLEAN_SWAP(uint32_t, w->a[11], p_3);
            w->a[11] = (uint32_t)((uint32_t)w->a[11] ^ (uint32_t)(xd_ror(p_3, 11)));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_rol(w->a[11], 11)));
            GLEAN_SWAP(uint32_t, w->a[10], p_2);
            w->a[10] = (uint32_t)((uint32_t)w->a[10] ^ (uint32_t)(xd_ror(p_2, 11)));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_rol(w->a[10], 11)));
            GLEAN_SWAP(uint32_t, w->a[9], p_1);
            w->a[9] = (uint32_t)((uint32_t)w->a[9] ^ (uint32_t)(xd_ror(p_1, 11)));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_rol(w->a[9], 11)));
            GLEAN_SWAP(uint32_t, w->a[8], p_0);
            w->a[8] = (uint32_t)((uint32_t)w->a[8] ^ (uint32_t)(xd_ror(p_0, 11)));
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_rol(w->a[8], 11)));
            GLEAN_SWAP(uint32_t, w->a[5], w->a[4]);
            GLEAN_SWAP(uint32_t, w->a[6], w->a[5]);
            GLEAN_SWAP(uint32_t, w->a[7], w->a[6]);
            q_3 = (uint32_t)((uint32_t)q_3 ^ (uint32_t)(xd_lane(((w->a[3] ^ w->a[7]) ^ w->a[11]))));
            q_2 = (uint32_t)((uint32_t)q_2 ^ (uint32_t)(xd_lane(((w->a[2] ^ w->a[6]) ^ w->a[10]))));
            q_1 = (uint32_t)((uint32_t)q_1 ^ (uint32_t)(xd_lane(((w->a[1] ^ w->a[5]) ^ w->a[9]))));
            q_0 = (uint32_t)((uint32_t)q_0 ^ (uint32_t)(xd_lane(((w->a[0] ^ w->a[4]) ^ w->a[8]))));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(xd_t1(xd_t2(q_3, q_1), xd_t2(q_2, q_0))));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(xd_t1(xd_t2(q_2, q_0), xd_t2(q_1, q_3))));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(xd_t1(xd_t2(q_1, q_3), xd_t2(q_0, q_2))));
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(xd_t1(xd_t2(q_0, q_2), xd_t2(q_3, q_1))));
            q_3 = (uint32_t)((uint32_t)q_3 ^ (uint32_t)(xd_lane(((w->a[3] ^ w->a[7]) ^ w->a[11]))));
            q_2 = (uint32_t)((uint32_t)q_2 ^ (uint32_t)(xd_lane(((w->a[2] ^ w->a[6]) ^ w->a[10]))));
            q_1 = (uint32_t)((uint32_t)q_1 ^ (uint32_t)(xd_lane(((w->a[1] ^ w->a[5]) ^ w->a[9]))));
            q_0 = (uint32_t)((uint32_t)q_0 ^ (uint32_t)(xd_lane(((w->a[0] ^ w->a[4]) ^ w->a[8]))));
            w->a[11] = (uint32_t)((uint32_t)w->a[11] ^ (uint32_t)(xd_e(p_2)));
            w->a[7] = (uint32_t)((uint32_t)w->a[7] ^ (uint32_t)(xd_e(p_2)));
            w->a[3] = (uint32_t)((uint32_t)w->a[3] ^ (uint32_t)(xd_e(p_2)));
            w->a[10] = (uint32_t)((uint32_t)w->a[10] ^ (uint32_t)(xd_e(p_1)));
            w->a[6] = (uint32_t)((uint32_t)w->a[6] ^ (uint32_t)(xd_e(p_1)));
            w->a[2] = (uint32_t)((uint32_t)w->a[2] ^ (uint32_t)(xd_e(p_1)));
            w->a[9] = (uint32_t)((uint32_t)w->a[9] ^ (uint32_t)(xd_e(p_0)));
            w->a[5] = (uint32_t)((uint32_t)w->a[5] ^ (uint32_t)(xd_e(p_0)));
            w->a[1] = (uint32_t)((uint32_t)w->a[1] ^ (uint32_t)(xd_e(p_0)));
            w->a[8] = (uint32_t)((uint32_t)w->a[8] ^ (uint32_t)(xd_e(p_3)));
            w->a[4] = (uint32_t)((uint32_t)w->a[4] ^ (uint32_t)(xd_e(p_3)));
            w->a[0] = (uint32_t)((uint32_t)w->a[0] ^ (uint32_t)(xd_e(p_3)));
            p_3 = (uint32_t)((uint32_t)p_3 ^ (uint32_t)(((w->a[3] ^ w->a[7]) ^ w->a[11])));
            p_2 = (uint32_t)((uint32_t)p_2 ^ (uint32_t)(((w->a[2] ^ w->a[6]) ^ w->a[10])));
            p_1 = (uint32_t)((uint32_t)p_1 ^ (uint32_t)(((w->a[1] ^ w->a[5]) ^ w->a[9])));
            p_0 = (uint32_t)((uint32_t)p_0 ^ (uint32_t)(((w->a[0] ^ w->a[4]) ^ w->a[8])));
            glean_true(q_0 == 0);
            glean_true(q_1 == 0);
            glean_true(q_2 == 0);
            glean_true(q_3 == 0);
        }
        glean_true(p_0 == 0);
        glean_true(p_1 == 0);
        glean_true(p_2 == 0);
        glean_true(p_3 == 0);
    }
}
