// words: the words every law may use for numbers with thirty-two bits after the point, held against the same sums done on twice the width.
//
// 4,096 pairs of numbers. the product is the whole product with its last thirty-two bits let go. the quotient times the divisor
// is within one divisor of the dividend. the root squared is not more than the number and the next root squared is. the
// logarithm has the whole part the number is written with. the long side of a corner and the root of a product are the largest
// whose squares are not more. the words are the ones glean printed for its own machine, so they are the ones every program runs on.
#include "tool.h"
#pragma GCC diagnostic ignored "-Wunused-function"
#include "../.build/glean_machine.inc"

static uint64_t coin(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
int main(void) {
    uint64_t s = 88172645463325252u; int ok = 1;
    for (int k = 0; k < 4096; k++) {
        const int64_t a = (int64_t)(coin(&s) >> (16 + k % 40)) + 1, b = ((int64_t)(coin(&s) >> (20 + k % 36)) + 1) * (k & 1 ? -1 : 1);
        const __int128 x = a, y = b, wide = x << 32, q = glean_divq(a, b), r = glean_sqrtq(a);
        const __int128 off = wide - q * y, room = y < 0 ? -y : y;
        ok &= glean_mulq(a, b) == (int64_t)((x * y) >> 32);
        if (wide / room > INT64_MAX) ok &= q == (y < 0 ? -INT64_MAX : INT64_MAX);          // past what the numbers hold: the largest
        else ok &= (off < 0 ? -off : off) < room;
        ok &= r * r <= wide && (r + 1) * (r + 1) > wide;
        ok &= (glean_log2q(a) >> 32) == 31 - __builtin_clzll((uint64_t)a);
        const __int128 c = glean_hypq(a, b), g = glean_rootq(a, (int64_t)room), both = x * x + y * y, prod = x * room;
        ok &= c * c <= both && (c + 1) * (c + 1) > both;
        ok &= g * g <= prod && (g + 1) * (g + 1) > prod;
    }
    printf("words: 4096 products, quotients, roots, logarithms and corners %s\n", ok ? "as they are on twice the width" : "are NOT as they are on twice the width");
    return !ok;
}
