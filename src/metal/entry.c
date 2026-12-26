#include <stdint.h>

#include "audio.h"
#include "platform.h"
#include "ramfb.h"
#include "tablet.h"
#include "../machine.c"

extern const char said_begin[], said_end[];
extern unsigned char __stack_bottom[];

static int exact_port(unsigned port, int width, uint64_t dim0, uint64_t dim1, size_t bytes) {
    const Reg *reg = Pt[port].reg;
    return reg && reg->dims == 2 && reg->bytes == width &&
           reg->dim[0] == dim0 && reg->dim[1] == dim1 && Pt[port].size == bytes;
}

static void connect_ports(void) {
    if (Pt[LIGHT].reg) {
        if (!exact_port(LIGHT, 4, ramfb_height, ramfb_width, ramfb_height * ramfb_stride) || !ramfb_open())
            die("glean metal portfolio: light shape or device unavailable");
        Pt[LIGHT].f = light_stream();
    }
    if (Pt[TOUCH].reg) {
        if (!exact_port(TOUCH, 4, 16, 4, GLASS) || !tablet_open())
            die("glean metal portfolio: touch shape or device unavailable");
        Pt[TOUCH].f = touch_stream();
        Pt[TOUCH].path = "virtio tablet";
        Pt[TOUCH].planes = 1;
    }
    if (Pt[SOUND].reg) {
#ifdef GLEAN_BRIDGE_BOARD
        const Reg *reg = Pt[SOUND].reg;
        const int sound_fits = reg->dims == 1 && reg->bytes == pcm_sample_bytes &&
                               reg->dim[0] == pcm_frames && Pt[SOUND].size == pcm_period;
#else
        const int sound_fits = exact_port(SOUND, pcm_sample_bytes, pcm_frames, pcm_channels, pcm_period);
#endif
        if (!sound_fits || !audio_open())
            die("glean metal portfolio: sound shape or device unavailable");
        Pt[SOUND].f = sound_stream();
    }
}

void stage_main(uint64_t current_el) {
    uart_start();
    if (current_el != 4) die("glean metal portfolio: expected arm64 el1");
    printf("glean metal portfolio: arm64 el1 entry, pl011 uart\n");
    const uintptr_t begin = (uintptr_t)said_begin, end = (uintptr_t)said_end;
    if (end < begin || *said_end || strlen(said_begin) != end - begin)
        die("glean metal portfolio: said extent or terminator differs");

    read_program(said_begin);
    if (!njourneys) die("glean metal portfolio: no named journey");
    connect_ports();
    pbit_init(1, 51);
    M.floor = (uintptr_t)__stack_bottom + 65536;
    for (size_t i = 0; i < njourneys; ++i) {
        if (journey(&journeys[i]) || M.wrong)
            die("glean metal portfolio: %s failed", journeys[i].name);
        for (unsigned seal = 0; seal < 4; ++seal)
            if (pbit_seal_word(seal)) die("glean metal portfolio: pbit kept a seal");
    }
    if (Pt[TOUCH].f) tablet_close();
    if (Pt[SOUND].f && !audio_close()) die("glean metal portfolio: device did not release the stream");
    printf("the machine: %" PRIu64 " words through a bank of %u bytes and a page of %zu, "
           "%" PRIu64 " numbers were asked for and %" PRIu64 " of them were wrong\n",
           M.words, (unsigned)pbit_resident_slab_bytes(), sizeof M.page, M.asked, M.wrong);
    printf("glean metal portfolio: %zu named journeys returned, %" PRIu64 " light crossings, %" PRIu64
           " touch crossings, %" PRIu64 " sound crossings\n",
           njourneys, Pt[LIGHT].times, Pt[TOUCH].times, Pt[SOUND].times);
    printf("glean metal portfolio: %zu arena bytes committed\n", arena_committed());
    uart_drain();
}
