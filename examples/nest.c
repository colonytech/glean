#include <stdio.h>
#include <string.h>
#define GLEAN_NEST_HERE
#include "../src/glean/nest.h"
#include "nest.inc"
#include "digest.h"

int main(void) {
    heap w = {{0}, {0}}, first = w;
    glean_nest *n = glean_nest_new();
    glean_nest_bind(&w, n);
    const uint64_t rest = glean_nest_settle(n);
    const int places = 300000;
    for (int k = 0; k < places; k++) lay(&w, (int64_t)k * 2654435761 % 1000003 - 500000);
    shift(&w, 29);
    carry(&w, 67);
    for (int k = 0; k < 1000; k++) trade2(&w, k, places - 1 - k);
    trade2(&w, 5, UINT64_C(1) << 40);                       /* a place a million million addresses away */
    const uint64_t far = glean_nest_settle(n), kept = glean_nest_kept(n);
    uint64_t said[4] = {far, w.count[0], (uint64_t)w.sum[0], kept};
    trade2_back(&w, 5, UINT64_C(1) << 40);
    for (int k = 1000; k-- > 0;) trade2_back(&w, k, places - 1 - k);
    carry_back(&w, 67);
    shift_back(&w, 29);
    for (int k = places; k-- > 0;) lay_back(&w, (int64_t)k * 2654435761 % 1000003 - 500000);
    const uint64_t back = glean_nest_settle(n);
    const int ok = !memcmp(&w, &first, sizeof w) && back == rest && rest == 0 && glean_nest_kept(n) == 0 && sizeof w == 16;
    glean_nest_end(n);
    printf("heap: a cursor of %zu bytes reached %d places of the nest, ", sizeof w, places);
    return says(digest(said, sizeof said), 0, ok ? 0 : 1);
}
