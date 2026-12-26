#include <fcntl.h>
#include <limits.h>
#include <sound/asound.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <unistd.h>

enum { PCM_RATE = 48000, PCM_CHANNELS = 2, PCM_FRAME_BYTES = PCM_CHANNELS * 2 };
typedef struct { const char *path; int fd; int submitted; } LinuxPcm;
static LinuxPcm pcm = {.fd = -1};

static int pcm_ioctl(int fd, unsigned long request, void *argument) {
    int result;
    do { result = ioctl(fd, request, argument); } while (result < 0 && errno == EINTR);
    return result;
}

static void pcm_mask(struct snd_pcm_hw_params *params, int key, unsigned value) {
    params->masks[key - SNDRV_PCM_HW_PARAM_FIRST_MASK].bits[value / 32] = 1u << (value % 32);
}

static struct snd_interval *pcm_interval(struct snd_pcm_hw_params *params, int key) {
    return &params->intervals[key - SNDRV_PCM_HW_PARAM_FIRST_INTERVAL];
}

static void pcm_fixed(struct snd_pcm_hw_params *params, int key, unsigned value) {
    *pcm_interval(params, key) = (struct snd_interval){.min = value, .max = value, .integer = 1};
}

static const char *pcm_prepare(int fd) {
    struct stat entry;
    struct snd_pcm_info info = {0};
    if (fstat(fd, &entry) || !S_ISCHR(entry.st_mode) ||
        pcm_ioctl(fd, SNDRV_PCM_IOCTL_INFO, &info) < 0 || info.stream != SNDRV_PCM_STREAM_PLAYBACK)
        return "the endpoint is not a linux pcm playback device";

    struct snd_pcm_hw_params params = {.rmask = UINT_MAX, .flags = SNDRV_PCM_HW_PARAMS_NORESAMPLE};
    pcm_mask(&params, SNDRV_PCM_HW_PARAM_ACCESS, SNDRV_PCM_ACCESS_RW_INTERLEAVED);
    pcm_mask(&params, SNDRV_PCM_HW_PARAM_FORMAT, SNDRV_PCM_FORMAT_S16_LE);
    pcm_mask(&params, SNDRV_PCM_HW_PARAM_SUBFORMAT, SNDRV_PCM_SUBFORMAT_STD);
    for (int key = SNDRV_PCM_HW_PARAM_FIRST_INTERVAL; key <= SNDRV_PCM_HW_PARAM_LAST_INTERVAL; key++)
        pcm_interval(&params, key)->max = UINT_MAX;
    pcm_fixed(&params, SNDRV_PCM_HW_PARAM_CHANNELS, PCM_CHANNELS);
    pcm_fixed(&params, SNDRV_PCM_HW_PARAM_RATE, PCM_RATE);
    pcm_fixed(&params, SNDRV_PCM_HW_PARAM_PERIOD_SIZE, PCM_RATE / 60);
    pcm_fixed(&params, SNDRV_PCM_HW_PARAM_PERIODS, 4);
    if (pcm_ioctl(fd, SNDRV_PCM_IOCTL_HW_PARAMS, &params) < 0)
        return "the device can not give 48000 hz signed 16 bit little-endian stereo pcm";

    const snd_pcm_uframes_t period = pcm_interval(&params, SNDRV_PCM_HW_PARAM_PERIOD_SIZE)->min;
    const snd_pcm_uframes_t buffer = pcm_interval(&params, SNDRV_PCM_HW_PARAM_BUFFER_SIZE)->min;
    if (!period || period > buffer || buffer > (unsigned long)LONG_MAX / 2)
        return "the device did not give a whole playback buffer";
    snd_pcm_uframes_t boundary = buffer;
    while (boundary <= ((unsigned long)LONG_MAX - buffer) / 2) boundary *= 2;
    struct snd_pcm_sw_params software = {
        .period_step = 1, .avail_min = period, .xfer_align = 1, .start_threshold = buffer,
        .stop_threshold = buffer, .boundary = boundary
    };
    if (pcm_ioctl(fd, SNDRV_PCM_IOCTL_SW_PARAMS, &software) < 0 ||
        pcm_ioctl(fd, SNDRV_PCM_IOCTL_PREPARE, NULL) < 0)
        return "the pcm device can not be prepared";
    return NULL;
}

static const char *pcm_open(LinuxPcm *out) {
    out->fd = open(out->path, O_RDWR | O_CLOEXEC);
    if (out->fd < 0) return strerror(errno);
    const char *error = pcm_prepare(out->fd);
    if (error) {
        close(out->fd);
        out->fd = -1;
    }
    return error;
}

static const char *pcm_submit(LinuxPcm *out, unsigned char *at, size_t frames) {
    while (frames) {
        struct snd_xferi transfer = {.buf = at, .frames = frames};
        if (pcm_ioctl(out->fd, SNDRV_PCM_IOCTL_WRITEI_FRAMES, &transfer) < 0) return strerror(errno);
        if (transfer.result <= 0 || (snd_pcm_uframes_t)transfer.result > frames)
            return "the pcm device did not take a whole frame prefix";
        const size_t written = (size_t)transfer.result;
        at += written * PCM_FRAME_BYTES;
        frames -= written;
        out->submitted = 1;
    }
    return NULL;
}

static const char *pcm_close(LinuxPcm *out, int failed) {
    const int request = failed ? SNDRV_PCM_IOCTL_DROP : SNDRV_PCM_IOCTL_DRAIN;
    const int error = out->submitted && pcm_ioctl(out->fd, request, NULL) < 0 ? errno : 0;
    const int closed = close(out->fd);
    out->fd = -1;
    return error ? strerror(error) : closed < 0 ? strerror(errno) : NULL;
}
