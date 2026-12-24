/* exact.c: the four words of exact.lean, held against the same sums done on twice the width.
 *
 * 4,096 pairs of numbers with thirty-two bits after the point. the product is the whole product with its last thirty-two bits
 * let go. the quotient times the divisor is within one divisor of the dividend. the root squared is not more than the number
 * and the next root squared is. the logarithm has the whole part the number is written with. then all of it is read back. */
#include <stdio.h>
#include <string.h>
#include "exact.inc"

static exact w, was;
static uint64_t coin(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
int main(void) {
    uint64_t s = 88172645463325252u, h = 1469598103934665603u;
    int ok = 1;
    for (int k = 0; k < 4096; k++) {
        w.x[k] = (int64_t)(coin(&s) >> (16 + k % 40)) + 1;
        w.y[k] = ((int64_t)(coin(&s) >> (20 + k % 36)) + 1) * (k & 1 ? -1 : 1);
    }
    was = w;
    reads(&w);
    for (int k = 0; k < 4096; k++) {
        const __int128 x = w.x[k], y = w.y[k], wide = x << 32, q = w.said[k][1], r = w.said[k][2];
        const __int128 off = wide - q * y, room = y < 0 ? -y : y;
        ok &= w.said[k][0] == (int64_t)((x * y) >> 32);
        if (wide / room > INT64_MAX) ok &= w.said[k][1] == (y < 0 ? -INT64_MAX : INT64_MAX);          /* past what the numbers hold: the largest */
        else ok &= (off < 0 ? -off : off) < room;
        ok &= r * r <= wide && (r + 1) * (r + 1) > wide;
        ok &= (w.said[k][3] >> 32) == 31 - __builtin_clzll((uint64_t)w.x[k]);
        const __int128 c = w.said[k][4], g = w.said[k][5], both = x * x + y * y, prod = x * room;
        ok &= c * c <= both && (c + 1) * (c + 1) > both;
        ok &= g * g <= prod && (g + 1) * (g + 1) > prod;
    }
    for (size_t i = 0; i < sizeof w; i++) h = (h ^ ((const unsigned char *)&w)[i]) * 1099511628211u;
    reads_back(&w); ok &= !memcmp(&w, &was, sizeof w);
    printf("%zu bytes, 4096 products, quotients, roots, logarithms and corners as they are on twice the width, %016llx, %s\n", sizeof w, (unsigned long long)h, ok ? "returned" : "FAILED");
    return !ok;
}
