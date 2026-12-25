// Scoring only. Lean independently decides where incremental elaboration can resume.
#include <lean/lean.h>

extern int setenv(const char *, const char *, int);
extern int unsetenv(const char *);

size_t glean_prefix_bytes(b_lean_obj_arg a, b_lean_obj_arg b) {
    const char *x = lean_string_cstr(a), *y = lean_string_cstr(b);
    const size_t ax = lean_string_size(a) - 1, by = lean_string_size(b) - 1;
    const size_t n = ax < by ? ax : by;
    size_t i = 0;
    while (n - i >= 64 && __builtin_memcmp(x + i, y + i, 64) == 0) i += 64;
    while (n - i >= 8) {
        uint64_t u, v;
        __builtin_memcpy(&u, x + i, 8);
        __builtin_memcpy(&v, y + i, 8);
        uint64_t diff = u ^ v;
        if (diff) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            return i + (size_t)(__builtin_ctzll(diff) >> 3);
#else
            return i + (size_t)(__builtin_clzll(diff) >> 3);
#endif
        }
        i += 8;
    }
    while (i < n && x[i] == y[i]) ++i;
    return i;
}

lean_obj_res glean_setenv(b_lean_obj_arg key, b_lean_obj_arg val, lean_obj_arg world) {
    const char *k = lean_string_cstr(key);
    const char *v = lean_string_cstr(val);
    if (v[0] == '\0') unsetenv(k);
    else setenv(k, v, 1);
    (void)world;
    return lean_io_result_mk_ok(lean_box(0));
}
