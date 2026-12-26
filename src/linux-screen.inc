#include <fcntl.h>
#include <linux/fb.h>
#include <sys/ioctl.h>
#include <unistd.h>

static int screen_field(const struct fb_bitfield *field, uint32_t offset) {
    return field->offset == offset && field->length == 8 && !field->msb_right;
}

static const char *screen_layout(LinuxScreen *screen, uint64_t width, uint64_t height) {
    struct fb_fix_screeninfo fixed;
    struct fb_var_screeninfo visible;
    if (ioctl(screen->fd, FBIOGET_FSCREENINFO, &fixed) < 0 ||
        ioctl(screen->fd, FBIOGET_VSCREENINFO, &visible) < 0)
        return strerror(errno);
    if (fixed.type != FB_TYPE_PACKED_PIXELS || fixed.visual != FB_VISUAL_TRUECOLOR ||
        visible.bits_per_pixel != 32 || visible.nonstd || visible.grayscale ||
        visible.xoffset || visible.yoffset || visible.transp.length ||
        !screen_field(&visible.red, 16) || !screen_field(&visible.green, 8) ||
        !screen_field(&visible.blue, 0))
        return "the framebuffer must expose packed xrgb8888 pixels from its visible origin";
    if (!width || !height || !fixed.line_length || width > visible.xres || height > visible.yres ||
        width * sizeof(uint32_t) > fixed.line_length || height > fixed.smem_len / fixed.line_length)
        return "the light plane is outside the visible framebuffer";
    if (screen->row && (screen->stride != fixed.line_length || screen->mapped != fixed.smem_len))
        return "the framebuffer geometry changed during the journey";
    screen->stride = fixed.line_length;
    screen->mapped = fixed.smem_len;
    screen->width = (size_t)width;
    screen->height = (size_t)height;
    return NULL;
}

static const char *screen_open(LinuxScreen *screen, uint64_t width, uint64_t height) {
    screen->fd = open(screen->path, O_RDWR | O_CLOEXEC);
    if (screen->fd < 0) return strerror(errno);
    const char *error = screen_layout(screen, width, height);
    if (error) {
        close(screen->fd);
        screen->fd = -1;
        return error;
    }
    screen->row = need(screen->width * sizeof(*screen->row));
#ifdef GLEAN_HOST_SCREEN_OBSERVE
    screen->readback = need(screen->width * screen->height * sizeof(*screen->row));
#endif
    return NULL;
}

static const char *screen_present(LinuxScreen *screen, const unsigned char *source) {
    const char *error = screen_layout(screen, screen->width, screen->height);
    if (error) return error;
    const size_t row_bytes = screen->width * sizeof(*screen->row);
    for (size_t y = 0; y < screen->height; y++, source += row_bytes) {
        for (size_t x = 0; x < screen->width; x++) {
            uint32_t value;
            memcpy(&value, source + x * sizeof(value), sizeof(value));
            screen->row[x] = (((value >> 2) & 255u) << 16) |
                             (((value >> 12) & 255u) << 8) |
                             ((value >> 22) & 255u);
        }
        const off_t at = (off_t)(y * screen->stride);
        ssize_t written;
        do { written = pwrite(screen->fd, screen->row, row_bytes, at); }
        while (written < 0 && errno == EINTR);
        if (written < 0) return strerror(errno);
        if ((size_t)written != row_bytes) return "the framebuffer accepted a short row";
#ifdef GLEAN_HOST_SCREEN_OBSERVE
        unsigned char *copy = screen->readback + y * row_bytes;
        if (pread(screen->fd, copy, row_bytes, at) != (ssize_t)row_bytes ||
            memcmp(copy, screen->row, row_bytes))
            return "framebuffer readback differs from the frame";
#endif
    }
#ifdef GLEAN_HOST_SCREEN_OBSERVE
    char *digest = sha_of(screen->readback, screen->height * row_bytes);
    printf("framebuffer: %llu %zu %zu %s\n", ++screen->frames, screen->width, screen->height, digest);
    fflush(stdout);
    free(digest);
    const struct timespec seen = {.tv_sec = 2};
    nanosleep(&seen, NULL);
#endif
    return NULL;
}

static const char *screen_close(LinuxScreen *screen) {
    free(screen->row);
#ifdef GLEAN_HOST_SCREEN_OBSERVE
    free(screen->readback);
#endif
    return close(screen->fd) < 0 ? strerror(errno) : NULL;
}
