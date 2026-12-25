#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "r107_xoodoo_glean.inc"
#include "r110_gimli384_glean.inc"

int main(void) {
    /* 1. Xoodoo-p[12] (5-factor exact theta^-1) */
    r107_xoodoo_world_shared xsh; memset(&xsh, 0, sizeof(xsh));
    xsh.rc[0]=0x58u; xsh.rc[1]=0x38u; xsh.rc[2]=0x3c0u; xsh.rc[3]=0xd0u;
    xsh.rc[4]=0x120u; xsh.rc[5]=0x14u; xsh.rc[6]=0x60u; xsh.rc[7]=0x2cu;
    xsh.rc[8]=0x380u; xsh.rc[9]=0xf0u; xsh.rc[10]=0x1a0u; xsh.rc[11]=0x12u;
    r107_xoodoo_world xw; memset(&xw, 0, sizeof(xw));
    for (uint32_t r = 0u; r < 12u; ++r) xoodoo_round(&xw, &xsh, r);
    int ok_xo = (xw.a[0] == 0x89d5d88du && xw.a[3] == 0xffa5a014u);
    for (uint32_t r = 12u; r > 0u; --r) xoodoo_round_back(&xw, &xsh, r - 1u);
    for (uint32_t i = 0u; i < 12u; ++i) if (xw.a[i] != 0u) ok_xo = 0;

    /* 2. Gimli-384 (3-line bit-triangular SP-box) */
    r110_gimli_world gw, go;
    for (uint32_t i = 0u; i < 12u; ++i) gw.s[i] = i * i * i + i * 0x9e3779b9u;
    go = gw;
    for (uint32_t rnd = 24u; rnd > 0u; --rnd) {
        for (uint32_t c = 0u; c < 4u; ++c) gimli_sp_col(&gw, c);
        if ((rnd & 3u) == 0u) gimli_small_swap_rc(&gw, 0x9e377900u | rnd);
        else if ((rnd & 3u) == 2u) gimli_big_swap(&gw);
    }
    int ok_gm = (gw.s[0] == 0xba11c85au && gw.s[3] == 0xd24c2c68u);
    for (uint32_t rnd = 1u; rnd <= 24u; ++rnd) {
        if ((rnd & 3u) == 0u) gimli_small_swap_rc_back(&gw, 0x9e377900u | rnd);
        else if ((rnd & 3u) == 2u) gimli_big_swap_back(&gw);
        for (uint32_t c = 4u; c > 0u; --c) gimli_sp_col_back(&gw, c - 1u);
    }
    ok_gm &= (memcmp(&gw, &go, sizeof(gw)) == 0);

    printf("GLEAN_EXAMPLES_HARVEST: xoodoo_p12=%d gimli_384=%d\n", ok_xo, ok_gm);
    return (ok_xo && ok_gm) ? 0 : 1;
}
