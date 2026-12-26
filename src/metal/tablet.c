#include <stdint.h>
#include <string.h>

#include "platform.h"
#include "ramfb.h"
#include "tablet.h"

enum {
    number_of_devices = 32, mmio_stride = 0x200, first_mmio = 0x0a000000,
    virtio_magic = 0x74726976, modern_version = 2, input_device = 18, queue_count = 16,
    device_features = 0x010, feature_select = 0x014, driver_features = 0x020,
    driver_feature_select = 0x024, queue_select = 0x030, queue_max = 0x034,
    queue_num = 0x038, queue_ready = 0x044, queue_notify = 0x050, irq_status = 0x060,
    irq_ack = 0x064, status = 0x070, queue_desc = 0x080, queue_driver = 0x090,
    queue_device = 0x0a0, device_config = 0x100,
    acknowledged = 1, driver = 2, driver_ok = 4, features_ok = 8, device_needs_reset = 64,
    queue_device_writes = 2, no_interrupt = 1, range_selector = 0x12,
    ev_syn = 0, ev_key = 1, ev_abs = 3, btn_left = 0x110, tablet_positions = 32768
};

typedef struct { uint64_t address; uint32_t length; uint16_t flags, next; } Descriptor;
typedef struct { uint16_t flags, index, ring[queue_count]; } Available;
typedef struct { uint32_t descriptor, count; } UsedRecord;
typedef struct { uint16_t flags, index; UsedRecord ring[queue_count]; } Used;
typedef struct { uint16_t type, code; uint32_t value; } InputEvent;
_Static_assert(sizeof(InputEvent) == 8 && sizeof(Descriptor) == 16, "virtio descriptor and event wire size");

static volatile uint32_t *transport;
static _Alignas(16) Descriptor descriptors[queue_count];
static _Alignas(2) Available available;
static _Alignas(4) volatile Used used;
static _Alignas(8) volatile InputEvent events[queue_count];
static uint16_t consumed;

static uint32_t get(unsigned offset) { return transport[offset / 4]; }
static void set(unsigned offset, uint32_t value) { transport[offset / 4] = value; }

static void address(unsigned offset, const volatile void *ptr) {
    const uint64_t p = (uintptr_t)ptr;
    set(offset, (uint32_t)p);
    set(offset + 4, (uint32_t)(p >> 32));
}

static int expected_range(unsigned char axis) {
    volatile unsigned char *config = (volatile unsigned char *)transport + device_config;
    config[0] = range_selector;
    config[1] = axis;
    return config[2] == 20 && get(device_config + 8) == 0 &&
           get(device_config + 12) == tablet_positions - 1;
}

int tablet_open(void) {
    unsigned i = 0;
    for (; i < number_of_devices; ++i) {
        transport = (volatile uint32_t *)(uintptr_t)(first_mmio + i * mmio_stride);
        if (get(0) == virtio_magic && get(4) == modern_version && get(8) == input_device) break;
    }
    if (i == number_of_devices) { transport = NULL; return 0; }
    set(status, 0);
    set(status, acknowledged);
    set(status, acknowledged | driver);
    set(feature_select, 1);
    if (!(get(device_features) & 1)) return 0;
    set(driver_feature_select, 0);
    set(driver_features, 0);
    set(driver_feature_select, 1);
    set(driver_features, 1);
    set(status, acknowledged | driver | features_ok);
    if (!(get(status) & features_ok) || !expected_range(0) || !expected_range(1)) return 0;
    set(queue_select, 0);
    if (get(queue_ready) || get(queue_max) < queue_count) return 0;
    set(queue_num, queue_count);
    available.flags = no_interrupt;
    for (unsigned k = 0; k < queue_count; ++k) {
        descriptors[k] = (Descriptor){(uintptr_t)&events[k], sizeof events[k], queue_device_writes, 0};
        available.ring[k] = (uint16_t)k;
    }
    available.index = queue_count;
    asm volatile("dsb sy" ::: "memory");
    address(queue_desc, descriptors);
    address(queue_driver, &available);
    address(queue_device, &used);
    set(queue_ready, 1);
    set(status, acknowledged | driver | features_ok | driver_ok);
    set(queue_notify, 0);
    printf("glean metal touch: virtio input MMIO 0x%lx, range 0..32767\n", (unsigned long)(uintptr_t)transport);
    return (get(status) & (driver_ok | device_needs_reset)) == driver_ok;
}

static int next(InputEvent *event) {
    while (used.index == consumed) {
        if (get(status) & device_needs_reset) return 0;
    }
    asm volatile("dsb sy" ::: "memory");
    const UsedRecord record = used.ring[consumed % queue_count];
    ++consumed;
    if (record.descriptor >= queue_count || record.count != sizeof *event) return 0;
    *event = events[record.descriptor];
    events[record.descriptor] = (InputEvent){0};
    available.ring[available.index % queue_count] = (uint16_t)record.descriptor;
    asm volatile("dsb sy" ::: "memory");
    ++available.index;
    asm volatile("dsb sy" ::: "memory");
    set(queue_notify, 0);
    const uint32_t pending_irq = get(irq_status);
    if (pending_irq) set(irq_ack, pending_irq);
    return 1;
}

static uint32_t fixed(uint32_t position, uint32_t dimension) {
    return position * (dimension * 256) / tablet_positions;
}

int tablet_read(void *target, size_t bytes) {
    if (bytes != 256) return 0;
    printf("glean metal touch: waiting for tablet report\n");
    uart_drain();

    uint32_t x = tablet_positions, y = tablet_positions;
    int down = 0;
    InputEvent event;
    while (next(&event)) {
        if (event.type == ev_abs && event.code == 0) x = event.value;
        if (event.type == ev_abs && event.code == 1) y = event.value;
        if (event.type == ev_key && event.code == btn_left) down = event.value == 1;
        if (event.type != ev_syn || event.code || !down || x >= tablet_positions || y >= tablet_positions)
            continue;
        const uint32_t lanes[4] = {fixed(x, ramfb_width), fixed(y, ramfb_height), 1, 1};
        memset(target, 0, bytes);
        memcpy(target, lanes, sizeof lanes);
        printf("glean metal touch: received %u %u, glass %u %u %u %u, descriptors %u\n",
               x, y, lanes[0], lanes[1], lanes[2], lanes[3], (unsigned)consumed);
        return 1;
    }
    return 0;
}

void tablet_close(void) {
    if (transport) set(status, 0);
}
