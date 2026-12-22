// Scoring only. Lean independently decides where incremental elaboration can resume.
#include <lean/lean.h>

size_t glean_prefix_bytes(b_lean_obj_arg a, b_lean_obj_arg b) {
    const char *x = lean_string_cstr(a), *y = lean_string_cstr(b);
    const size_t ax = lean_string_size(a) - 1, by = lean_string_size(b) - 1;
    const size_t n = ax < by ? ax : by;
    size_t i = 0;
    while (n - i >= 64 && __builtin_memcmp(x + i, y + i, 64) == 0) i += 64;
    while (i < n && x[i] == y[i]) ++i;
    return i;
}
