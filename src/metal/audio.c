#include <stdint.h>

#include "audio.h"

enum {
    mmio_first = 0x0a000000, mmio_stride = 0x200, mmio_count = 32,
    virtio_magic = 0x74726976, modern = 2, sound_device = 25,
    device_features = 0x010, feature_select = 0x014, driver_features = 0x020,
    driver_feature_select = 0x024, queue_select = 0x030, queue_max = 0x034,
    queue_size = 0x038, queue_ready = 0x044, queue_notify = 0x050,
    irq_status = 0x060, irq_ack = 0x064, device_status = 0x070,
    queue_desc = 0x080, queue_avail = 0x090, queue_used = 0x0a0, device_config = 0x100,
    acknowledged = 1, driver = 2, driver_ok = 4, features_ok = 8, needs_reset = 64,
    controlq = 0, eventq = 1, txq = 2, rxq = 3, queue_count = 8,
    chaining = 1, writing = 2, no_interrupt = 1,
    pcm_info = 0x100, pcm_set_params = 0x101, pcm_prepare = 0x102,
    pcm_release = 0x103, pcm_start = 0x104, pcm_stop = 0x105, snd_success = 0x8000,
    format_s16 = 5, freq_48000 = 7, playback = 0
};

typedef struct { uint64_t address; uint32_t length; uint16_t flags, next; } Descriptor;
typedef struct { uint16_t flags, index, ring[queue_count]; } Available;
typedef struct { uint32_t descriptor, length; } UsedEntry;
typedef struct { uint16_t flags, index; UsedEntry ring[queue_count]; } Used;
typedef struct {
    _Alignas(16) Descriptor descriptor[queue_count];
    _Alignas(2) Available available;
    _Alignas(4) volatile Used used;
    uint16_t consumed;
} Queue;

typedef struct { uint32_t code, stream; } Request;
typedef struct { uint32_t code, start, count, response_bytes; } Query;
typedef struct {
    uint32_t node, features;
    uint32_t formats_lo, formats_hi, rates_lo, rates_hi;
    uint8_t direction, min_channels, max_channels, reserved[5];
} PcmStream;
typedef struct { uint32_t status; PcmStream stream; } Info;
typedef struct {
    Request request;
    uint32_t buffer, period, features;
    uint8_t channels, format, frequency, reserved;
} Parameters;
typedef struct { uint32_t status, latency; } TransferResult;

_Static_assert(sizeof(Descriptor) == 16 && sizeof(PcmStream) == 32 && sizeof(Info) == 36,
               "descriptor and pcm stream info layouts");
_Static_assert(sizeof(Query) == 16 && sizeof(Parameters) == 24 && sizeof(TransferResult) == 8,
               "pcm request and status layouts");

static Queue queues[4];
static uint32_t event_buffers[queue_count][2];
static volatile uint32_t *transport;
static unsigned periods;

static uint32_t get(unsigned offset) { return transport[offset / 4]; }
static void put(unsigned offset, uint32_t value) { transport[offset / 4] = value; }

static void address(unsigned offset, const volatile void *ptr) {
    const uint64_t wire = (uintptr_t)ptr;
    put(offset, (uint32_t)wire);
    put(offset + 4, (uint32_t)(wire >> 32));
}

static Descriptor descriptor(const volatile void *data, uint32_t bytes, uint16_t flags, uint16_t next) {
    return (Descriptor){(uintptr_t)data, bytes, flags, next};
}

static int init_queue(unsigned id) {
    Queue *queue = &queues[id];
    put(queue_select, id);
    if (get(queue_ready) || get(queue_max) < queue_count) return 0;
    put(queue_size, queue_count);
    queue->available.flags = no_interrupt;
    if (id == eventq) {
        for (unsigned i = 0; i < queue_count; ++i) {
            queue->descriptor[i] = descriptor(event_buffers[i], sizeof event_buffers[i], writing, 0);
            queue->available.ring[i] = (uint16_t)i;
        }
        queue->available.index = queue_count;
    }
    asm volatile("dsb sy" ::: "memory");
    address(queue_desc, queue->descriptor);
    address(queue_avail, &queue->available);
    address(queue_used, &queue->used);
    put(queue_ready, 1);
    return 1;
}

/* a reply is whole when the device says how much of it it wrote, between the least a reply can be and the room
   it was given. a device may say less than it wrote: qemu before 9 says four bytes for a stream's shape and
   writes all of it. so a control reply is taken by the status it carries, and what stands after the status is
   what the driver laid there, nothing, unless the device wrote it. */
static int execute(unsigned id, uint32_t least, uint32_t most) {
    Queue *queue = &queues[id];
    queue->available.ring[queue->available.index % queue_count] = 0;
    asm volatile("dsb sy" ::: "memory");
    ++queue->available.index;
    asm volatile("dsb sy" ::: "memory");
    put(queue_notify, id);
    while (queue->used.index == queue->consumed) {
        if (get(device_status) & needs_reset) return 0;
    }
    asm volatile("dsb sy" ::: "memory");
    const UsedEntry entry = queue->used.ring[queue->consumed % queue_count];
    ++queue->consumed;
    const uint32_t flags = get(irq_status);
    if (flags) put(irq_ack, flags);
    if (entry.descriptor || entry.length < least || entry.length > most) {
        printf("glean metal sound: queue %u used descriptor %u bytes %u, expected %u to %u\n",
               id, entry.descriptor, entry.length, least, most);
        return 0;
    }
    return 1;
}

static int control(const void *command, uint32_t command_bytes, volatile void *reply, uint32_t reply_bytes) {
    Queue *queue = &queues[controlq];
    queue->descriptor[0] = descriptor(command, command_bytes, chaining, 1);
    queue->descriptor[1] = descriptor(reply, reply_bytes, writing, 0);
    const int complete = execute(controlq, sizeof(uint32_t), reply_bytes);
    const uint32_t status = *(volatile uint32_t *)reply;
    if (!complete || status != snd_success) {
        printf("glean metal sound: control %x reported %x\n", *(const uint32_t *)command, status);
        return 0;
    }
    return 1;
}

static int transition(uint32_t code) {
    const Request command = {code, 0};
    volatile uint32_t reply = 0;
    return control(&command, sizeof command, &reply, sizeof reply);
}

int audio_open(void) {
    unsigned slot = 0;
    for (; slot < mmio_count; ++slot) {
        transport = (volatile uint32_t *)(uintptr_t)(mmio_first + slot * mmio_stride);
        if (get(0) == virtio_magic && get(4) == modern && get(8) == sound_device) break;
    }
    if (slot == mmio_count) { transport = NULL; return 0; }
    put(device_status, 0);
    put(device_status, acknowledged | driver);
    put(feature_select, 1);
    if (!(get(device_features) & 1)) return 0;
    put(driver_feature_select, 0);
    put(driver_features, 0);
    put(driver_feature_select, 1);
    put(driver_features, 1);
    put(device_status, acknowledged | driver | features_ok);
    if (!(get(device_status) & features_ok) || get(device_config) ||
        get(device_config + 4) != 1 || get(device_config + 8)) return 0;
    for (unsigned id = 0; id <= rxq; ++id) if (!init_queue(id)) return 0;
    put(device_status, acknowledged | driver | features_ok | driver_ok);
    put(queue_notify, eventq);

    const Query query = {pcm_info, 0, 1, sizeof(PcmStream)};
    volatile Info info = {0};
    if (!control(&query, sizeof query, &info, sizeof info) ||
        info.stream.direction != playback || info.stream.min_channels > pcm_channels ||
        info.stream.max_channels < pcm_channels || !(info.stream.formats_lo & (1U << format_s16)) ||
        !(info.stream.rates_lo & (1U << freq_48000))) return 0;

    const Parameters params = {{pcm_set_params, 0}, 4 * pcm_period, pcm_period, 0,
                               pcm_channels, format_s16, freq_48000, 0};
    volatile uint32_t reply = 0;
    if (!control(&params, sizeof params, &reply, sizeof reply) ||
        !transition(pcm_prepare) || !transition(pcm_start)) return 0;
    printf("glean metal sound: virtio mmio 0x%lx, stream 0, %u channel(s), s16le 48000 hz\n",
           (unsigned long)(uintptr_t)transport, (unsigned)pcm_channels);
    return 1;
}

int audio_submit(const void *samples, size_t bytes) {
    if (bytes != pcm_period) return 0;
    Queue *queue = &queues[txq];
    const uint32_t stream = 0;
    volatile TransferResult reply = {0};
    queue->descriptor[0] = descriptor(&stream, sizeof stream, chaining, 1);
    queue->descriptor[1] = descriptor(samples, (uint32_t)bytes, chaining, 2);
    queue->descriptor[2] = descriptor(&reply, sizeof reply, writing, 0);
    if (!execute(txq, sizeof reply, sizeof reply) || reply.status != snd_success) {
        printf("glean metal sound: pcm transfer failed, status %x\n", reply.status);
        return 0;
    }
    printf("glean metal sound: crossing %u, %zu bytes consumed, device latency %u bytes\n",
           ++periods, bytes, reply.latency);
    return 1;
}

int audio_close(void) {
    uint64_t now, first, frequency;
    asm volatile("mrs %0, cntvct_el0" : "=r"(first));
    asm volatile("mrs %0, cntfrq_el0" : "=r"(frequency));
    const uint64_t drain = frequency / 12 + 1;
    if (!frequency) return 0;
    do {
        asm volatile("mrs %0, cntvct_el0" : "=r"(now));
    } while (now - first < drain);
    printf("glean metal sound: backend drain %lu ticks at %lu hz\n",
           (unsigned long)(now - first), (unsigned long)frequency);
    const int stopped = transition(pcm_stop) && transition(pcm_release);
    put(device_status, 0);
    return stopped;
}
