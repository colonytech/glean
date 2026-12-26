#include <stdint.h>

typedef unsigned __int128 wide_word;

/* one quotient bit and a restored remainder from each source bit */
wide_word __udivti3(wide_word value, wide_word divisor) {
    if (!divisor)
        __builtin_trap();

    wide_word quotient = 0;
    wide_word remainder = 0;
    for (unsigned bit = 128; bit != 0; --bit) {
        const int carried = (remainder >> 127) != 0;
        remainder = (remainder << 1) | ((value >> (bit - 1)) & 1);
        const int subtract = carried || remainder >= divisor;
        if (subtract)
            remainder -= divisor;
        quotient = (quotient << 1) | (wide_word)subtract;
    }
    return quotient;
}
