#include <stdio.h>
static uint64_t digest(const void *p, size_t n) { const unsigned char *b = (const unsigned char *)p; uint64_t h = 14695981039346656037u; while (n--) h = (h ^ *b++) * 1099511628211u; return h; }
static int says(uint64_t far, uint64_t first, uint64_t back) { printf("%016llx %s\n", (unsigned long long)far, back == first ? "returned" : "LOST"); return back != first; }
