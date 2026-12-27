// One held contact. All three endpoints are kernel devices.
#include "linux-screen.h"
#include "linux-screen.inc"
#include "linux-pcm.inc"
#include "linux-tablet.inc"

static LinuxScreen display = {.fd = -1};
static const char *endpoint(const char *key, const char *path) {
    const char *s = getenv(key);
    return s && *s ? s : path;
}
static const char *host_open(void) {
    display.path = endpoint("GLEAN_SCREEN", "/dev/fb0");
    pcm.path = endpoint("GLEAN_AUDIO", "/dev/snd/pcmC0D0p");
    tablet.path = endpoint("GLEAN_TABLET", "/dev/input/event1");
    tablet.width = 128;
    tablet.height = 72;
    const char *error = tablet_open(&tablet);
    if (!error) error = screen_open(&display, 128, 72);
    if (!error) error = pcm_open(&pcm);
    return error;
}
static const char *host_touch(void *p) {
    fprintf(stderr, "waiting-for-contact\n");
    return tablet_sample(&tablet, p);
}
static const char *host_light(const void *p) { return screen_present(&display,p); }
static const char *host_sound(const void *p) { return pcm_submit(&pcm,(unsigned char *)p,800); }
static const char *host_close(void) {
    const char *err = pcm_close(&pcm,0);
    const char *screen_error = screen_close(&display);
    if (close(tablet.fd)) return "could not release the tablet";
    return err ? err : screen_error;
}
