/* lent.c: the wire of lent.lean.
 *
 * 4,096 places are read twice on a borrowed wire: once strung, and once with the wire given back by a longer road. both
 * readings find twice what the place says, both leave the wire nothing, and both come back to the bytes they left. with
 * GLEAN_TRUE the strung reading asks nothing of its numbers, and the other is asked once for every wire, out and back. */
#include <stdio.h>
#include <string.h>
#include "lent.inc"

static lent w, was, read;
int main(void) {
    int ok = 1;
    uint64_t x = 88172645463325252u;
    for (int k = 0; k < 4096; k++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; w.a[k] = x; }
    was = w;
    reads(&w);
    for (int k = 0; k < 4096; k++) ok &= w.said[k] == (uint64_t)(was.a[k] + was.a[k]) && w.a[k] == was.a[k];
    read = w;
    uint64_t h = 1469598103934665603u;
    for (size_t i = 0; i < sizeof w; i++) h = (h ^ ((const unsigned char *)&w)[i]) * 1099511628211u;
    reads_back(&w); ok &= !memcmp(&w, &was, sizeof w);
    asks(&w); ok &= !memcmp(&w, &read, sizeof w);
    asks_back(&w); ok &= !memcmp(&w, &was, sizeof w);
    printf("4096 wires read strung and 4096 by a longer road, %016llx, %s\n", (unsigned long long)h, ok ? "returned" : "FAILED");
    return !ok;
}
