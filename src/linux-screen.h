#ifndef GLEAN_LINUX_SCREEN_H
#define GLEAN_LINUX_SCREEN_H

typedef struct {
    const char *path;
    int fd;
    size_t width, height, stride, mapped;
    uint32_t *row;
#ifdef GLEAN_HOST_SCREEN_OBSERVE
    unsigned char *readback;
    unsigned long long frames;
#endif
} LinuxScreen;

static const char *screen_open(LinuxScreen *, uint64_t width, uint64_t height);
static const char *screen_present(LinuxScreen *, const unsigned char *);
static const char *screen_close(LinuxScreen *);

#endif
