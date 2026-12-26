#include <fcntl.h>
#include <linux/input.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <unistd.h>

enum { TABLET_RANGE = 32768, TABLET_FP = 256 };
typedef struct { const char *path; int fd; uint64_t width, height; } LinuxTablet;
static LinuxTablet tablet = {.fd = -1};

static int tablet_axes(int fd, struct input_absinfo *x, struct input_absinfo *y) {
    return ioctl(fd, EVIOCGABS(ABS_X), x) >= 0 && ioctl(fd, EVIOCGABS(ABS_Y), y) >= 0;
}

static const char *tablet_open(LinuxTablet *device) {
    const int fd = open(device->path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return strerror(errno);
    struct stat entry;
    struct input_absinfo x, y;
    unsigned char keys[KEY_MAX / 8 + 1] = {0};
    if (fstat(fd, &entry) || !S_ISCHR(entry.st_mode) || !tablet_axes(fd, &x, &y) ||
        x.minimum != 0 || y.minimum != 0 || x.maximum != TABLET_RANGE - 1 ||
        y.maximum != TABLET_RANGE - 1 ||
        ioctl(fd, EVIOCGBIT(EV_KEY, sizeof keys), keys) < 0 ||
        !(keys[BTN_LEFT / 8] & (1u << (BTN_LEFT % 8)))) {
        close(fd);
        return "the endpoint does not give absolute tablet axes and a left button";
    }
    device->fd = fd;
    return NULL;
}

static uint32_t tablet_fixed(uint32_t position, uint64_t extent) {
    return (uint32_t)(position * (extent * TABLET_FP) / TABLET_RANGE);
}

static const char *tablet_sample(const LinuxTablet *device, unsigned char *plane) {
    struct input_absinfo x, y;
    if (!tablet_axes(device->fd, &x, &y)) return "the tablet axes can not be read";
    int32_t pos_x = x.value, pos_y = y.value;
    int pressed = 0;
#ifdef GLEAN_HOST_TABLET_OBSERVE
    puts("tablet: waiting for a held contact");
    fflush(stdout);
#endif
    for (;;) {
        struct input_event event;
        ssize_t count;
        do { count = read(device->fd, &event, sizeof event); } while (count < 0 && errno == EINTR);
        if (count != sizeof event) return count < 0 ? strerror(errno) : "the tablet gave a partial event";
        if (event.type == EV_ABS && event.code == ABS_X) pos_x = event.value;
        if (event.type == EV_ABS && event.code == ABS_Y) pos_y = event.value;
        if (event.type == EV_KEY && event.code == BTN_LEFT && event.value <= 1) pressed = event.value == 1;
        if (event.type != EV_SYN) continue;
        if (event.code == SYN_DROPPED) return "the tablet queue dropped events before the contact";
        if (event.code != SYN_REPORT || !pressed || (uint32_t)pos_x >= TABLET_RANGE ||
            (uint32_t)pos_y >= TABLET_RANGE) continue;
        const uint32_t point[4] = {tablet_fixed((uint32_t)pos_x, device->width),
            tablet_fixed((uint32_t)pos_y, device->height), 1, 1};
        memcpy(plane, point, sizeof point);
#ifdef GLEAN_HOST_TABLET_OBSERVE
        printf("tablet: contact %" PRId32 " %" PRId32 ", glass %" PRIu32 " %" PRIu32 " 1 1\n",
               pos_x, pos_y, point[0], point[1]);
        fflush(stdout);
#endif
        return NULL;
    }
}
