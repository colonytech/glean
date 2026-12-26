#include <stdint.h>
#include <string.h>

#include "platform.h"
#include "ramfb.h"

enum {
    fw_base = 0x09020000, fw_directory = 0x0019, fw_dma_select = 8,
    fw_dma_write = 16, fw_dma_error = 1, field_bytes = 56, uart_base = 0x09000000
};

typedef struct {
    uint64_t scanout;
    uint32_t fourcc, flags, width, height, stride;
} __attribute__((packed)) RamFbConfig;

typedef struct {
    uint32_t control, length;
    uint64_t address;
} FwDma;

_Static_assert(sizeof(RamFbConfig) == 28, "ramfb descriptor must have 28 wire bytes");
_Static_assert(sizeof(FwDma) == 16, "fw cfg dma descriptor must have 16 wire bytes");

static _Alignas(4096) uint32_t framebuffer[ramfb_width * ramfb_height];
static _Alignas(16) volatile FwDma dma;
static _Alignas(16) RamFbConfig config;
static unsigned crossings;

static uint32_t read_be(unsigned n) {
    volatile const uint8_t *data = (volatile const uint8_t *)(uintptr_t)fw_base;
    uint32_t value = 0;
    for (unsigned i = 0; i < n; ++i) value = (value << 8) | *data;
    return value;
}

static uint16_t directory_file(const char *name) {
    volatile uint16_t *select = (volatile uint16_t *)(uintptr_t)(fw_base + 8);
    *select = __builtin_bswap16(fw_directory);
    const uint32_t count = read_be(4);
    if (count > 1024) return 0;
    for (uint32_t i = 0; i < count; ++i) {
        const uint32_t size = read_be(4);
        const uint16_t entry = (uint16_t)read_be(2);
        (void)read_be(2);
        char found[field_bytes];
        for (unsigned char k = 0; k < sizeof found; ++k) found[k] = (char)read_be(1);
        found[sizeof found - 1] = 0;
        if (!strcmp(name, found)) return size == sizeof config ? entry : 0;
    }
    return 0;
}

int ramfb_open(void) {
    const uint16_t file = directory_file("etc/ramfb");
    if (!file) return 0;
    const uint32_t xrgb8888 = (uint32_t)'X' | (uint32_t)'R' << 8 |
                              (uint32_t)'2' << 16 | (uint32_t)'4' << 24;
    config.scanout = __builtin_bswap64((uintptr_t)framebuffer);
    config.fourcc = __builtin_bswap32(xrgb8888);
    config.flags = 0;
    config.width = __builtin_bswap32(ramfb_width);
    config.height = __builtin_bswap32(ramfb_height);
    config.stride = __builtin_bswap32(ramfb_stride);

    dma.control = __builtin_bswap32((uint32_t)file << 16 | fw_dma_select | fw_dma_write);
    dma.length = __builtin_bswap32(sizeof config);
    dma.address = __builtin_bswap64((uintptr_t)&config);
    asm volatile("dsb sy" ::: "memory");
    volatile uint64_t *address = (volatile uint64_t *)(uintptr_t)(fw_base + 16);
    *address = __builtin_bswap64((uintptr_t)&dma);
    asm volatile("dsb sy" ::: "memory");
    return __builtin_bswap32(dma.control) == 0;
}

static int acknowledge_capture(void) {
    volatile const uint32_t *status = (volatile const uint32_t *)(uintptr_t)(uart_base + 0x18);
    volatile const uint32_t *data = (volatile const uint32_t *)(uintptr_t)uart_base;
    while (*status & 0x10) {}
    return (*data & 0xfff) == 'g';
}

int ramfb_submit(const void *plane, size_t bytes) {
    if (bytes != sizeof framebuffer) return 0;
    const unsigned char *pixels = plane;
    for (size_t i = 0; i < sizeof framebuffer / sizeof *framebuffer; ++i) {
        uint32_t source;
        memcpy(&source, pixels + sizeof source * i, sizeof source);
        framebuffer[i] = ((source >> 2) & 255) << 16 |
                         ((source >> 12) & 255) << 8 |
                         ((source >> 22) & 255);
    }
    asm volatile("dsb sy" ::: "memory");
    printf("glean metal light: crossing %u\n", ++crossings);
    uart_drain();
    return acknowledge_capture();
}
