/* machine.c: the words of machine.lean, held against answers written down beforehand.
 *
 * 53 rows each name a word, what it is handed and the one answer the standard gives: a third that is not exact, a sum that ends on
 * the line between two numbers and goes to the even one, what is past the largest, nothing over nothing, the sign that what is
 * left takes, a product and a sum made at once where making them apart would lose the answer, whole numbers held at both
 * ends, and whole numbers carried around at theirs. the other rows are handed bits as they come. then all of it is read back. */
#include <stdio.h>
#include <string.h>
#include "machine.inc"

#define S(h) ((int64_t)(int32_t)UINT32_C(h))
static machine w, was;
static const struct { int f; uint64_t x, y, z; int64_t want; } row[] = {
    {0, UINT64_C(0x3f800000), UINT64_C(0x40000000), UINT64_C(0x0), S(0x40400000)}, {0, UINT64_C(0x3dcccccd), UINT64_C(0x3e4ccccd), UINT64_C(0x0), S(0x3e99999a)},
    {0, UINT64_C(0x7f800000), UINT64_C(0xff800000), UINT64_C(0x0), S(0x7fc00000)}, {1, UINT64_C(0x3f800000), UINT64_C(0x3f800000), UINT64_C(0x0), 0},
    {2, UINT64_C(0x7f7fffff), UINT64_C(0x40000000), UINT64_C(0x0), S(0x7f800000)}, {2, UINT64_C(0x80000000), UINT64_C(0x3f800000), UINT64_C(0x0), S(0x80000000)},
    {3, UINT64_C(0x3f800000), UINT64_C(0x40400000), UINT64_C(0x0), S(0x3eaaaaab)}, {3, UINT64_C(0x3f800000), UINT64_C(0x0), UINT64_C(0x0), S(0x7f800000)},
    {3, UINT64_C(0x0), UINT64_C(0x0), UINT64_C(0x0), S(0x7fc00000)}, {4, UINT64_C(0x40b00000), UINT64_C(0x40000000), UINT64_C(0x0), S(0x3fc00000)},
    {4, UINT64_C(0xc0b00000), UINT64_C(0x40000000), UINT64_C(0x0), S(0xbfc00000)}, {5, UINT64_C(0x3f800000), UINT64_C(0x40000000), UINT64_C(0x0), -1},
    {5, UINT64_C(0x40000000), UINT64_C(0x3f800000), UINT64_C(0x0), 1}, {5, UINT64_C(0x80000000), UINT64_C(0x0), UINT64_C(0x0), 0},
    {5, UINT64_C(0x7fc00000), UINT64_C(0x3f800000), UINT64_C(0x0), 2}, {6, UINT64_C(0x3f800800), UINT64_C(0x3f800800), UINT64_C(0xbf801000), S(0x33800000)},
    {7, UINT64_C(0x3dcccccd), UINT64_C(0x0), UINT64_C(0x0), (int64_t)UINT64_C(0x3fb99999a0000000)}, {8, UINT64_C(0x402ccccd), UINT64_C(0x0), UINT64_C(0x0), 2},
    {8, UINT64_C(0xc02ccccd), UINT64_C(0x0), UINT64_C(0x0), -2}, {8, UINT64_C(0x7fc00000), UINT64_C(0x0), UINT64_C(0x0), 0},
    {8, UINT64_C(0x501502f9), UINT64_C(0x0), UINT64_C(0x0), INT32_MAX}, {8, UINT64_C(0xff800000), UINT64_C(0x0), UINT64_C(0x0), INT32_MIN},
    {9, UINT64_C(0x501502f9), UINT64_C(0x0), UINT64_C(0x0), INT64_C(10000000000)}, {10, UINT64_C(0x1000001), UINT64_C(0x0), UINT64_C(0x0), S(0x4b800000)},
    {10, UINT64_C(0x1000003), UINT64_C(0x0), UINT64_C(0x0), S(0x4b800002)}, {11, UINT64_C(0x7fffffffffffffff), UINT64_C(0x0), UINT64_C(0x0), S(0x5f000000)},
    {12, UINT64_C(0x3fb999999999999a), UINT64_C(0x3fc999999999999a), UINT64_C(0x0), (int64_t)UINT64_C(0x3fd3333333333334)}, {13, UINT64_C(0x3ff0000000000000), UINT64_C(0x3ff0000000000000), UINT64_C(0x0), 0},
    {14, UINT64_C(0x4008000000000000), UINT64_C(0x4000000000000000), UINT64_C(0x0), (int64_t)UINT64_C(0x4018000000000000)}, {15, UINT64_C(0x3ff0000000000000), UINT64_C(0x4008000000000000), UINT64_C(0x0), (int64_t)UINT64_C(0x3fd5555555555555)},
    {16, UINT64_C(0x4016000000000000), UINT64_C(0x4000000000000000), UINT64_C(0x0), (int64_t)UINT64_C(0x3ff8000000000000)}, {17, UINT64_C(0x7ff8000000000000), UINT64_C(0x7ff8000000000000), UINT64_C(0x0), 2},
    {17, UINT64_C(0x3ff0000000000000), UINT64_C(0x4000000000000000), UINT64_C(0x0), -1}, {18, UINT64_C(0x3ff0000002000000), UINT64_C(0x3ff0000002000000), UINT64_C(0xbff0000004000000), (int64_t)UINT64_C(0x3c90000000000000)},
    {19, UINT64_C(0x4000000000000000), UINT64_C(0x0), UINT64_C(0x0), (int64_t)UINT64_C(0x3ff6a09e667f3bcd)}, {19, UINT64_C(0xbff0000000000000), UINT64_C(0x0), UINT64_C(0x0), (int64_t)UINT64_C(0x7ff8000000000000)},
    {19, UINT64_C(0x4010000000000000), UINT64_C(0x0), UINT64_C(0x0), (int64_t)UINT64_C(0x4000000000000000)}, {20, UINT64_C(0x3fb999999999999a), UINT64_C(0x0), UINT64_C(0x0), S(0x3dcccccd)},
    {20, UINT64_C(0x4c70000000000000), UINT64_C(0x0), UINT64_C(0x0), S(0x7f800000)}, {21, UINT64_C(0x4c70000000000000), UINT64_C(0x0), UINT64_C(0x0), INT32_MAX},
    {21, UINT64_C(0xc004000000000000), UINT64_C(0x0), UINT64_C(0x0), -2}, {22, UINT64_C(0x7ff8000000000000), UINT64_C(0x0), UINT64_C(0x0), 0},
    {22, UINT64_C(0x4c70000000000000), UINT64_C(0x0), UINT64_C(0x0), INT64_MAX}, {23, UINT64_C(0xffffffffffffffff), UINT64_C(0x0), UINT64_C(0x0), (int64_t)UINT64_C(0xbff0000000000000)},
    {24, UINT64_C(0x20000000000001), UINT64_C(0x0), UINT64_C(0x0), (int64_t)UINT64_C(0x4340000000000000)},
    {25, UINT64_C(0x7fffffffffffffff), UINT64_C(0x1), UINT64_C(0x0), (int64_t)UINT64_C(0x8000000000000000)}, {26, UINT64_C(0x8000000000000000), UINT64_C(0x1), UINT64_C(0x0), INT64_MAX},
    {27, UINT64_C(0x100000000), UINT64_C(0x100000000), UINT64_C(0x0), 0}, {27, UINT64_C(0xffffffffffffffff), UINT64_C(0xffffffffffffffff), UINT64_C(0x0), 1},
    {28, UINT64_C(0x1), UINT64_C(0x3f), UINT64_C(0x0), (int64_t)UINT64_C(0x8000000000000000)}, {28, UINT64_C(0x1), UINT64_C(0x40), UINT64_C(0x0), 1},
    {29, UINT64_C(0xffffffffffffffff), UINT64_C(0x3c), UINT64_C(0x0), 15}, {29, UINT64_C(0x8000000000000000), UINT64_C(0x3f), UINT64_C(0x0), 1} };
static uint64_t coin(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
int main(void) {
    uint64_t s = 88172645463325252u, h = 1469598103934665603u;
    const int rows = (int)(sizeof row / sizeof row[0]);
    int ok = 1;
    for (int k = 0; k < 4096; k++) {
        w.x[k] = (int64_t)(k < rows ? row[k].x : coin(&s)); w.y[k] = (int64_t)(k < rows ? row[k].y : coin(&s)); w.z[k] = (int64_t)(k < rows ? row[k].z : coin(&s));
    }
    was = w;
    reads(&w);
    for (int k = 0; k < rows; k++) ok &= w.said[k][row[k].f] == row[k].want;
    for (size_t i = 0; i < sizeof w; i++) h = (h ^ ((const unsigned char *)&w)[i]) * 1099511628211u;
    reads_back(&w); ok &= !memcmp(&w, &was, sizeof w);
    printf("%zu bytes, %d answers written down beforehand, %016llx, %s\n", sizeof w, rows, (unsigned long long)h, ok ? "returned" : "FAILED");
    return !ok;
}
