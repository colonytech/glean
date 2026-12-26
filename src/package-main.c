#include "package.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(__APPLE__)
extern const unsigned char packaged_begin[] __asm("section$start$__TEXT$__glean");
extern const unsigned char packaged_end[] __asm("section$end$__TEXT$__glean");
#elif defined(__ELF__) || defined(_WIN32)
extern const unsigned char packaged_begin[];
extern const unsigned char packaged_end[];
#else
#error "this platform needs embedded package section bounds"
#endif
extern int glean_goes_text(const char *text, int argc, char **argv);

int main(int argc, char **argv) {
    const uintptr_t first = (uintptr_t)packaged_begin;
    const uintptr_t end = (uintptr_t)packaged_end;
    if (end <= first || end - first <= glean_package_prefix + 1 ||
        memcmp(packaged_begin, GLEAN_PACKAGE_MAGIC, glean_package_prefix)) {
        fputs("glean package: invalid frame\n", stderr);
        return 2;
    }
    const unsigned char *payload = packaged_begin + glean_package_prefix;
    const size_t count = end - first - glean_package_prefix - 1;
    if (payload[count] != 0 || memchr(payload, 0, count)) {
        fputs("glean package: invalid payload terminator\n", stderr);
        return 2;
    }
    return glean_goes_text((const char *)payload, argc - 1, argv + 1);
}
