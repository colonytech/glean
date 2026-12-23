/* 4,096 grains, 600 dates out and 600 back */
#include <stdint.h>
typedef struct fall fall;
static int32_t push[4096][3]; static uint8_t lies[4096];
static void pushes(const fall *f);
#include "fall.inc"
#include "digest.h"
static fall w;
/* what pushes a grain, from where it is and nothing else: its weight, and the slope it has sunk into */
static void pushes(const fall *f) {
    for (int i = 0; i < 4096; i++) {
        const int32_t under = (f->x[i][0] >> 2) - f->x[i][2];
        push[i][0] = under > 0 ? -(under >> 5) : 0; push[i][1] = 0; push[i][2] = -900 + (under > 0 ? under >> 3 : 0); lies[i] = under > 0;
    }
}
int main(void) {
    for (int i = 0; i < 4096; i++) {
        const uint32_t h = (uint32_t)i * 2654435761u;
        w.x[i][0] = (int32_t)(h >> 12); w.x[i][1] = (int32_t)(h * 31u >> 12); w.x[i][2] = (1 << 19) + (int32_t)(h * 77u >> 11); w.met[i] = -1;
    }
    const uint64_t first = digest(&w, sizeof w);
    for (int t = 0; t < 600; t++) date(&w, t);
    const uint64_t far = digest(&w, sizeof w);
    for (int t = 600; t-- > 0;) date_back(&w, t);
    return says(far, first, digest(&w, sizeof w));
}
