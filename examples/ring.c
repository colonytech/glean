/* ring.c: the ring of ring.glean, walked and crossed.
 *
 * a hundred thousand and three dates are walked one at a time, and then crossed on the ladder: the same bytes. three of them
 * walked back are the hundred thousand, crossed. sixteen parcels are held by an observer, eight of them among the 4,096 that
 * are kept and eight far out on a ring of 2^63 that is kept nowhere: what he holds of the first eight is what the ring holds
 * there. then a quintillion dates are crossed, and crossed back. */
#include <stdio.h>
#include <string.h>
#include "ring.inc"

static ring w, was, walked;
int main(void) {
    for (int k = 0; k < 16; k++) w.who[k] = k < 8 ? k * 511 : INT64_C(1000000000000000) * (k - 7) + k;
    was = w;
    for (int n = 0; n < 100003; n++) { turns(&w, 0); looks(&w, 0); }
    walked = w; w = was;
    crosses(&w, 100003);
    int same = !memcmp(&walked, &w, sizeof w), kept = 1;
    for (int k = 0; k < 8; k++) kept &= w.held[k] == w.th[k * 511];
    for (int n = 0; n < 3; n++) { looks_back(&walked, 0); turns_back(&walked, 0); }
    crosses_back(&w, 100003); crosses(&w, 100000);
    same &= !memcmp(&walked, &w, sizeof w);
    w = was;
    const int64_t far_ = INT64_C(1000000000000000000);
    int rungs = 0;
    for (int j = 0; j < 63; j++) rungs += (int)(far_ >> j & 1);
    crosses(&w, far_);
    uint64_t h = 1469598103934665603u;
    for (size_t i = 0; i < sizeof w; i++) h = (h ^ ((const unsigned char *)&w)[i]) * 1099511628211u;
    crosses_back(&w, far_);
    const int back = !memcmp(&was, &w, sizeof w);
    printf("%zu bytes, date 10^18 in %d rungs %016llx, %s\n", sizeof w, rungs, (unsigned long long)h, same && kept && back ? "returned" : "FAILED");
    return !(same && kept && back);
}
