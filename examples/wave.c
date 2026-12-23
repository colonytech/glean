/* 20,000 dates out and 20,000 back */
#include "wave.inc"
#include "digest.h"
static wave w;
int main(void) {
    const uint64_t rest = digest(&w, sizeof w);
    plucked(&w);
    const uint64_t first = digest(&w, sizeof w);
    for (int t = 0; t < 20000; t++) date(&w);
    const uint64_t far = digest(&w, sizeof w);
    for (int t = 20000; t-- > 0;) date_back(&w);
    const uint64_t back = digest(&w, sizeof w);
    plucked_back(&w);
    return says(far, first, back) || rest != digest(&w, sizeof w);
}
