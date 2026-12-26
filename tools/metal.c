// read named stock journeys on the arm64 virt board, against the same checked image on the host.
#include "tool.h"
#include <sys/socket.h>
#include <sys/un.h>

extern int glean_goes(const char *, int, char **);

typedef struct {
    char *name;
    unsigned ram, arena, stack;
} Board;

static const Board small = {"small", 128, 16, 2};
static const Board heap = {"heap", 128, 96, 2};
static const Board recursive = {"recursive", 128, 16, 16};
static const Board wide = {"wide", 1024, 768, 16};

typedef struct {
    unsigned width, height, frames, channels, crossings;
} Device;

static const Device stage = {128, 72, 800, 2, 96};
static const Device bridge = {64, 36, 400, 1, 64};

static const struct { char *name; const Board *board; const Device *device; } corpus[] = {
    {"asks", &recursive, NULL}, {"braid", &small, NULL}, {"cursor", &small, NULL}, {"exact", &small, NULL},
    {"fall", &small, NULL}, {"far", &small, NULL}, {"heap", &small, NULL}, {"kinds", &small, NULL},
    {"lent", &small, NULL}, {"lives", &small, NULL}, {"machine", &small, NULL}, {"nest", &heap, NULL},
    {"one", &small, NULL}, {"quantum", &wide, NULL}, {"ring", &small, NULL}, {"shared", &small, NULL}, {"wave", &small, NULL},
    {"stage", &small, &stage}, {"bridge", &small, &bridge},
};

static Ran report(char *const argv[], const char *dir, const char *label, int seconds) {
    Ran r = run(argv, (How){.seconds = seconds});
    spit(at_path(dir, say("%s.log", label)), r.out, r.out_n);
    spit(at_path(dir, say("%s.stderr", label)), r.err, r.err_n);
    if (r.code || r.err_n) die("%s: %s came back with %d; read %s", dir, label, r.code, r.err);
    return r;
}

static List names_of(const Ran *said, const Device *device) {
    const char *why;
    const J *program = json(said->out, &why);
    if (!program) die("the sealed program cannot be read: %s", why);
    if (strlen(said->out) != said->out_n) die("the sealed program contains a null byte");
    const J *worlds = at(program, "worlds"), *journeys = at(program, "journeys");
    if (!is(worlds, J_ARR) || !worlds->len || !is(journeys, J_ARR) || !journeys->len)
        die("the sealed program has no worlds or named journeys");
    unsigned ports = 0;
    for (size_t w = 0; w < worlds->len; ++w) {
        const J *world = worlds->v[w], *regs = at(world, "registers");
        if (!is(at(world, "closed"), J_TRUE) || !is(regs, J_ARR)) die("the world is not closed");
        for (size_t r = 0; r < regs->len; ++r) {
            const char *on = str(at(regs->v[r], "on"));
            if (!on) continue;
            if (!device) die("the portless board scope cannot admit a device register");
            const unsigned bit = !strcmp(on, "light") ? 1 : !strcmp(on, "touch") ? 2 : !strcmp(on, "sound") ? 4 : 0;
            if (!bit || (ports & bit)) die("the board could not bind the %s register", on);
            ports |= bit;
        }
    }
    if (device && ports != 7) die("the device board requires light, touch and sound");
    List names = {0};
    for (size_t i = 0; i < journeys->len; ++i) {
        const char *name = str(at(journeys->v[i], "name"));
        if (!name || !*name) die("a sealed journey has no name");
        push(&names, say("%s: ", name));
    }
    return names;
}

static List readback(const char *transcript, const List *names, const char *label) {
    List all = lines(transcript), result = {0};
    for (size_t i = 0; i < all.n; ++i) {
        char *line = all.v[i];
        if (result.n < names->n && starts(line, names->v[result.n]) && ends(line, ", returned")) {
            push(&result, line);
        } else if (result.n == names->n && starts(line, "the machine: ") &&
                   ends(line, "and 0 of them were wrong")) {
            push(&result, line);
        }
    }
    if (result.n != names->n + 1) die("%s: one or more named journeys failed to return", label);
    return result;
}

static void same(const List *expected, const List *actual, const char *label) {
    if (expected->n != actual->n) die("%s: readback lengths differ", label);
    for (size_t i = 0; i < expected->n; ++i)
        if (strcmp(expected->v[i], actual->v[i])) die("%s: %s differs from %s", label, actual->v[i], expected->v[i]);
}

static void check_payload(const char *path, const Ran *said) {
    size_t size;
    char *elf = slurp(path, &size);
    if (!elf || size <= said->out_n) die("%s: the kernel cannot hold the sealed program", path);
    size_t copies = 0;
    for (size_t i = 0; i < size - said->out_n; ++i)
        if (elf[i] == said->out[0] && !elf[i + said->out_n] &&
            !memcmp(elf + i, said->out, said->out_n)) ++copies;
    if (copies != 1) die("%s: expected exactly one copy of the sealed program", path);
}

static void build_board(const Board *board, const Device *device, char *cc, char *ld, const char *dir, char *image) {
    const char *sources[] = {"src/metal/entry.c", "src/metal/platform.c", "src/metal/audio.c",
        "src/metal/ramfb.c", "src/metal/tablet.c", "src/metal/arithmetic.c", "src/metal/musl/fmod.c",
        "src/metal/musl/fmodf.c", "src/qbit/boundary.c", "src/pbit/pbit_core.c"};
    const char *assembly[] = {"src/metal/boot.s", "src/metal/jump.s", "src/metal/payload.s"};
    List objects = {0};
    for (size_t i = 0; i < sizeof sources / sizeof *sources; ++i) {
        const char *name = strrchr(sources[i], '/') + 1;
        char *object = at_path(dir, say("%s.o", name));
        report(ARGV(cc, "--target=aarch64-none-elf", "-mcpu=cortex-a57", "-mstrict-align",
                    "-ffreestanding", "-fno-math-errno", "-fno-builtin", "-fno-stack-protector",
                    "-fno-vectorize", "-fno-slp-vectorize", "-ffunction-sections", "-fdata-sections",
                    "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-DGLEAN_RUNTIME_ONLY",
                    "-DGLEAN_FREESTANDING", say("-DGLEAN_ARENA_MIB=%u", board->arena),
                    device && device->channels == 1 ? "-DGLEAN_BRIDGE_BOARD" : "-DGLEAN_STAGE_BOARD",
                    "-Isrc/metal/headers", "-Isrc", "-I.build", "-c", (char *)sources[i], "-o", object),
               dir, name, 120);
        push(&objects, object);
    }
    for (size_t i = 0; i < sizeof assembly / sizeof *assembly; ++i) {
        const char *name = strrchr(assembly[i], '/') + 1;
        char *object = at_path(dir, say("%s.o", name));
        report(ARGV(cc, "--target=aarch64-none-elf", "-mcpu=cortex-a57", "-ffreestanding",
                    "-x", "assembler-with-cpp", say("-DPAYLOAD_PATH=\"%s\"", at_path(dir, "said.json")),
                    "-c", (char *)assembly[i], "-o", object), dir, name, 120);
        push(&objects, object);
    }
    List link = {0};
    char *const first[] = {ld, "-T", "src/metal/virt.ld", "--gc-sections", say("-Map=%s", at_path(dir, "kernel.map")),
                           say("--defsym=ram_mib=%u", board->ram), say("--defsym=stack_mib=%u", board->stack)};
    for (size_t i = 0; i < sizeof first / sizeof *first; ++i) push(&link, first[i]);
    for (size_t i = 0; i < objects.n; ++i) push(&link, objects.v[i]);
    push(&link, "-o"); push(&link, image); push(&link, NULL);
    report(link.v, dir, "link", 120);
}

static void set_le32(unsigned char *target, unsigned value) {
    for (unsigned lane = 0; lane < 4; ++lane) target[lane] = (unsigned char)(value >> (8 * lane));
}

static unsigned read_le32(const unsigned char *source) {
    return (unsigned)source[0] | (unsigned)source[1] << 8 | (unsigned)source[2] << 16 | (unsigned)source[3] << 24;
}

static const unsigned axis_x = 10000, axis_y = 20000;

static void host_glass(const Device *device, const char *path) {
    unsigned char plane[256] = {0};
    set_le32(plane, axis_x * device->width * 256 / 32768);
    set_le32(plane + 4, axis_y * device->height * 256 / 32768);
    set_le32(plane + 8, 1);
    set_le32(plane + 12, 1);
    spit(path, plane, sizeof plane);
}

static Ran host_readback(char *self, char *payload, char *mode, const char *dir, const Device *device) {
    if (!device) return report(ARGV(self, "--host", payload, mode), dir, mode + 2, 900);
    return report(ARGV(self, "--host", payload, mode, "--touch", at_path(dir, "host.glass"),
                       "--light", at_path(dir, say("%s.rgb10", mode + 2)),
                       "--sound", at_path(dir, say("%s.pcm", mode + 2))), dir, mode + 2, 900);
}

static pid_t board_pid;
static const char *board_socket_dir;

static void close_board(void) {
    if (board_pid > 0) {
        kill(board_pid, SIGKILL);
        while (waitpid(board_pid, NULL, 0) == -1 && errno == EINTR) {}
        board_pid = 0;
    }
    if (board_socket_dir) {
        unlink(at_path(board_socket_dir, "uart"));
        unlink(at_path(board_socket_dir, "qmp"));
        rmdir(board_socket_dir);
        board_socket_dir = NULL;
    }
}

static void pause_board(void) {
    struct timespec delay = {.tv_nsec = 30000000};
    nanosleep(&delay, NULL);
}

static int connect_board(const char *path) {
    struct sockaddr_un address = {0};
    address.sun_family = AF_UNIX;
    if (strlen(path) >= sizeof address.sun_path) die("%s: board socket path too long", path);
    strcpy(address.sun_path, path);
    const double until = now_ms() + 6000;
    do {
        const int fd = socket(AF_UNIX, SOCK_STREAM, 0);
        if (fd < 0) die("socket: %s", strerror(errno));
        if (!connect(fd, (struct sockaddr *)&address, sizeof address)) return fd;
        const int error = errno;
        close(fd);
        if (error != ENOENT && error != ECONNREFUSED) die("%s: %s", path, strerror(error));
        pause_board();
    } while (now_ms() < until);
    die("%s: the board socket did not open", path);
    return -1;
}

static int read_board_line(int fd, Buf *line, double until) {
    line->n = 0;
    put(line, "", 0);
    for (;;) {
        const double left = until - now_ms();
        if (left < 1) die("timed out waiting on the board");
        struct pollfd ready = {.fd = fd, .events = POLLIN};
        int seen = poll(&ready, 1, (int)left);
        if (seen < 0 && errno == EINTR) continue;
        if (seen <= 0) die("the board socket stopped responding");
        char byte;
        const ssize_t got = read(fd, &byte, 1);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) die("board read: %s", strerror(errno));
        if (!got) {
            if (line->n) die("the board sent a partial line");
            return 0;
        }
        put(line, &byte, 1);
        if (line->n > 65536) die("the board sent an oversized line");
        if (byte == '\n') return 1;
    }
}

static void send_board(int fd, const char *message) {
    size_t left = strlen(message);
    while (left) {
        const ssize_t wrote = write(fd, message, left);
        if (wrote < 0 && errno == EINTR) continue;
        if (wrote <= 0) die("board write: %s", strerror(errno));
        message += wrote;
        left -= (size_t)wrote;
    }
}

static const J *qmp_record(int fd, FILE *log, Buf *line, double until) {
    if (!read_board_line(fd, line, until)) die("the qmp connection closed");
    if (fputs(line->s, log) < 0 || fflush(log)) die("cannot keep the qmp response");
    const char *why;
    const J *message = json(line->s, &why);
    if (!is(message, J_OBJ)) die("qmp did not return an object: %s", why ? why : "unexpected value");
    if (at(message, "error")) die("qmp failed: %s", line->s);
    return message;
}

static const J *qmp(int fd, FILE *log, Buf *line, const char *command, double until) {
    if (fputs(command, log) < 0 || fflush(log)) die("cannot keep the qmp request");
    send_board(fd, command);
    for (;;) {
        const J *result = at(qmp_record(fd, log, line, until), "return");
        if (result) return result;
    }
}

static const unsigned char *rgb_for_scan(const Device *device, const unsigned char *source) {
    const size_t pixels = device->width * device->height;
    unsigned char *rgb = need(pixels * 3);
    for (size_t i = 0; i < pixels; ++i) {
        const unsigned word = read_le32(source + 4 * i);
        rgb[3 * i] = (unsigned char)(word >> 2);
        rgb[3 * i + 1] = (unsigned char)(word >> 12);
        rgb[3 * i + 2] = (unsigned char)(word >> 22);
    }
    return rgb;
}

static int image_matches(const Device *device, const char *path, const unsigned char *rgb) {
    size_t bytes;
    char *ppm = slurp(path, &bytes);
    if (!ppm || !starts(ppm, "P6\n")) die("%s: absent or invalid ppm", path);
    const char *content = ppm + 3;
    while (*content == '#') {
        content = strchr(content, '\n');
        if (!content) die("%s: invalid ppm comment", path);
        ++content;
    }
    const char *shape = say("%u %u\n255\n", device->width, device->height);
    const size_t header = (size_t)(content - ppm) + strlen(shape);
    const size_t pixels = device->width * device->height * 3;
    const int matches = starts(content, shape) && bytes >= header && bytes - header == pixels &&
                        !memcmp(ppm + header, rgb, pixels);
    free(ppm);
    return matches;
}

static void scan_board(const Device *device, const char *dir, unsigned crossing,
                       const unsigned char *source, int monitor, FILE *wire, Buf *response, double until) {
    char *path = at_path(dir, say("crossing-%u.ppm", crossing));
    Buf request = {0};
    add(&request, "{\"execute\":\"screendump\",\"arguments\":{\"format\":\"ppm\",\"filename\":");
    json_string(&request, path);
    add(&request, "}}\n");
    const unsigned char *rgb = rgb_for_scan(device, source);
    int matched = 0;
    for (int attempt = 0; attempt < 20 && !matched; ++attempt) {
        qmp(monitor, wire, response, request.s, until);
        matched = image_matches(device, path, rgb);
        if (!matched) pause_board();
    }
    if (!matched || chmod(path, 0600)) die("%s: light crossing %u did not match the host", dir, crossing);
    free((void *)rgb);
    free(request.s);
}

static void exact_file(const char *dir, const char *first, const char *second, size_t expected) {
    size_t left_size, right_size;
    char *left = slurp(at_path(dir, first), &left_size), *right = slurp(at_path(dir, second), &right_size);
    if (!left || !right || left_size != expected || right_size != expected || memcmp(left, right, expected))
        die("%s: %s and %s have different port bytes", dir, first, second);
    free(left);
    free(right);
}

static void check_audio(const Device *device, const char *dir, const char *wav_path, size_t bytes) {
    size_t wav_size, pcm_size;
    const unsigned char *wav = (unsigned char *)slurp(wav_path, &wav_size);
    const char *pcm = slurp(at_path(dir, "walked.pcm"), &pcm_size);
    const unsigned reported_frequency = device->channels == 1 ? 44100 : 48000;
    if (!wav || !pcm || wav_size != bytes + 44 || pcm_size != bytes ||
        memcmp(wav, "RIFF", 4) || memcmp(wav + 8, "WAVEfmt ", 8) || memcmp(wav + 36, "data", 4) ||
        read_le32(wav + 16) != 16 || read_le32(wav + 20) != (2u << 16 | 1u) ||
        read_le32(wav + 24) != reported_frequency || read_le32(wav + 28) != reported_frequency * 4 ||
        read_le32(wav + 32) != (16u << 16 | 4u) || memcmp(wav + 44, pcm, bytes))
        die("%s: the physical pcm byte stream does not match the host", dir);
    spit(at_path(dir, "captured.pcm"), wav + 44, bytes);
    free((void *)wav);
    free((void *)pcm);
}

static void check_backend(const Device *device, const J *audio) {
    if (!is(audio, J_ARR) || audio->len != 1) die("exactly one audio backend is required");
    const char *driver = str(at(audio->v[0], "driver"));
    const J *out = at(audio->v[0], "out");
    if (!driver || strcmp(driver, "wav")) die("the audio backend is not wav");
    if (device->channels == 1) {
        if (!is(at(out, "mixing-engine"), J_FALSE) || !is(at(out, "fixed-settings"), J_FALSE))
            die("the mono audio backend must consume the stream without mixing");
    } else {
        const J *frequency = at(out, "frequency");
        if (!is_whole(frequency) || frequency->i != 48000) die("the stereo backend must use 48000 hz");
    }
}

static Ran device_board(const Device *device, char *qemu, const char *dir, char *image) {
    const size_t plane_size = device->width * device->height * 4;
    const unsigned period_bytes = device->frames * device->channels * 2;
    const size_t rgb_bytes = device->crossings * plane_size, pcm_bytes = device->crossings * period_bytes;
    exact_file(dir, "walked.rgb10", "coded.rgb10", rgb_bytes);
    exact_file(dir, "walked.pcm", "coded.pcm", pcm_bytes);
    const unsigned char *rgb = (unsigned char *)slurp(at_path(dir, "walked.rgb10"), NULL);
    if (!rgb) die("%s: the hosted light planes are unavailable", dir);
    board_socket_dir = tempdir("/tmp");
    char *uart_path = at_path(board_socket_dir, "uart"), *qmp_path = at_path(board_socket_dir, "qmp");
    char *wav_path = at_path(dir, "raw-backend.wav"), *err_path = at_path(dir, "uart.stderr");
    const char *format = device->channels == 1 ? "out.mixing-engine=off,out.fixed-settings=off" :
                                                "out.frequency=48000,out.channels=2,out.format=s16";
    char *const args[] = {qemu, "-machine", "virt", "-cpu", "cortex-a57", "-accel", "tcg", "-m", "128M",
        "-nodefaults", "-display", "none", "-device", "ramfb", "-global", "virtio-mmio.force-legacy=false",
        "-device", "virtio-tablet-device", "-audiodev", say("wav,id=ports,path=%s,%s", wav_path, format),
        "-device", "virtio-sound-device,audiodev=ports,streams=1", "-serial", say("unix:%s,server=on,wait=on", uart_path),
        "-qmp", say("unix:%s,server=on,wait=off", qmp_path), "-monitor", "none", "-no-reboot", "-kernel", image, NULL};
    board_pid = fork();
    if (board_pid < 0) die("qemu fork: %s", strerror(errno));
    if (!board_pid) {
        int discard = open("/dev/null", O_RDWR), err = open(err_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (discard < 0 || err < 0 || dup2(discard, 0) < 0 || dup2(discard, 1) < 0 || dup2(err, 2) < 0) _exit(126);
        close(discard);
        close(err);
        execvp(qemu, args);
        _exit(127);
    }
    const int serial = connect_board(uart_path), monitor = connect_board(qmp_path);
    const char *uart_log = at_path(dir, "uart.log");
    FILE *wire = fopen(at_path(dir, "qmp.jsonl"), "wb"), *log = fopen(uart_log, "wb");
    if (!wire || !log) die("%s: unable to keep board traces", dir);
    const double until = now_ms() + 60000;
    Buf response = {0}, line = {0};
    if (!at(qmp_record(monitor, wire, &response, until), "QMP")) die("missing qmp greeting");
    qmp(monitor, wire, &response, "{\"execute\":\"qmp_capabilities\"}\n", until);
    check_backend(device, qmp(monitor, wire, &response, "{\"execute\":\"query-audiodevs\"}\n", until));
    unsigned injected = 0, touched = 0, shown = 0, sounded = 0;
    const unsigned glass_x = axis_x * device->width * 256 / 32768;
    const unsigned glass_y = axis_y * device->height * 256 / 32768;
    char *input = say("{\"execute\":\"input-send-event\",\"arguments\":{\"events\":["
                      "{\"type\":\"abs\",\"data\":{\"axis\":\"x\",\"value\":%u}},"
                      "{\"type\":\"abs\",\"data\":{\"axis\":\"y\",\"value\":%u}},"
                      "{\"type\":\"btn\",\"data\":{\"down\":true,\"button\":\"left\"}}]}}\n", axis_x, axis_y);
    while (read_board_line(serial, &line, until)) {
        if (fputs(line.s, log) < 0 || fflush(log)) die("could not keep the uart trace");
        if (!strcmp(line.s, "glean metal touch: waiting for tablet report\n")) {
            qmp(monitor, wire, &response, input, until);
            ++injected;
        } else if (starts(line.s, "glean metal touch: received ")) {
            ++touched;
            if (strcmp(line.s, say("glean metal touch: received %u %u, glass %u %u 1 1, descriptors %u\n",
                                   axis_x, axis_y, glass_x, glass_y, touched * 4)))
                die("%s: touch report %u differs", dir, touched);
        } else if (starts(line.s, "glean metal light: crossing ")) {
            ++shown;
            if (shown > device->crossings || strcmp(line.s, say("glean metal light: crossing %u\n", shown)))
                die("%s: unexpected light crossing %u", dir, shown);
            scan_board(device, dir, shown, rgb + (shown - 1) * plane_size, monitor, wire, &response, until);
            send_board(serial, "g");
        } else if (starts(line.s, "glean metal sound: crossing ")) {
            ++sounded;
            if (!starts(line.s, say("glean metal sound: crossing %u, %u bytes consumed, ", sounded, period_bytes)))
                die("%s: unexpected sound crossing %u", dir, sounded);
        } else if (starts(line.s, "glean metal journey: refused ")) die("%s: %s", dir, line.s);
    }
    close(serial);
    close(monitor);
    if (fclose(wire) || fclose(log)) die("could not close the board traces");
    int status;
    for (;;) {
        const pid_t waited = waitpid(board_pid, &status, WNOHANG);
        if (waited == board_pid) break;
        if (waited < 0 && errno != EINTR) die("qemu wait: %s", strerror(errno));
        if (now_ms() >= until) die("%s: qemu did not power off", dir);
        pause_board();
    }
    board_pid = 0;
    close_board();
    Ran result = {.code = WIFEXITED(status) ? WEXITSTATUS(status) : 1};
    result.out = slurp(uart_log, &result.out_n);
    result.err = slurp(err_path, &result.err_n);
    const char *executable = strrchr(qemu, '/');
    executable = executable ? executable + 1 : qemu;
    const char *waiting = say("%s: -serial unix:%s,server=on,wait=on: info: QEMU waiting for connection on: "
                              "disconnected:unix:%s,server=on\n", executable, uart_path, uart_path);
    const char *voice_notice = say("%s: warning: audio: 'audio-wav' backend does not support 2147483647 playback voices, max 1\n",
                                   executable);
    if (!result.out || !result.err || result.code) die("%s: qemu device run came back with %d", dir, result.code);
    const char *diagnostics = result.err;
    /* the same notice in the words qemu had for it before 9 */
    const char *voice_notice_before = "audio: Driver `wav' does not support 2147483647 playback voices, max 1\n";
    /* a pc's video bios, which this board never runs. qemu says so where the host does not carry the file */
    const char *bios_notice = "Could not open option rom 'vgabios-ramfb.bin': No such file or directory\n";
    if (device->channels == 1 && starts(diagnostics, voice_notice)) diagnostics += strlen(voice_notice);
    else if (device->channels == 1 && starts(diagnostics, voice_notice_before)) diagnostics += strlen(voice_notice_before);
    if (starts(diagnostics, waiting)) diagnostics += strlen(waiting);
    if (starts(diagnostics, bios_notice)) diagnostics += strlen(bios_notice);
    if (*diagnostics) die("%s: unexpected qemu diagnostics, read %s", dir, err_path);
    if (shown != device->crossings || sounded != device->crossings || injected != touched || touched + 1 != device->crossings)
        die("%s: incomplete observed port crossings", dir);
    if (!strstr(result.out, say("stream 0, %u channel(s), s16le 48000 hz", device->channels)))
        die("%s: the device did not confirm the pcm shape", dir);
    check_audio(device, dir, wav_path, pcm_bytes);
    printf("%u ramfb scans, %u live tablet reports, %zu pcm bytes\n", shown, touched, pcm_bytes);
    free((void *)rgb);
    return result;
}

static void one(char *name, const Board *board, const Device *device, const char *root, char *self, char **tools) {
    const char *dir = at_path(root, name);
    char *source = device == &bridge ? "examples/bridge" : say("examples/%s.glean", name);
    char *payload = at_path(dir, "said.json"), *image = at_path(dir, "kernel.elf");
    mkdirs(dir);
    Ran said = report(ARGV(tools[0], "--said", source), dir, "check", 120);
    List names = names_of(&said, device);
    spit(payload, said.out, said.out_n);
    if (device) host_glass(device, at_path(dir, "host.glass"));
    Ran walked = host_readback(self, payload, "--walked", dir, device);
    Ran coded = host_readback(self, payload, "--coded", dir, device);
    List expected = readback(walked.out, &names, "walked");
    List host = readback(coded.out, &names, "coded");
    same(&expected, &host, "coded");
    build_board(board, device, tools[1], tools[2], dir, image);
    check_payload(image, &said);
    Ran bare = device ? device_board(device, tools[3], dir, image) : report(ARGV(tools[3], "-machine", "virt", "-cpu", "cortex-a57", "-accel", "tcg",
                           "-m", say("%uM", board->ram), "-nodefaults", "-display", "none", "-serial", "stdio",
                           "-monitor", "none", "-no-reboot", "-kernel", image), dir, "uart", 900);
    const char *entry = "glean metal portfolio: arm64 el1 entry, pl011 uart\n";
    const unsigned crossings = device ? device->crossings : 0;
    const char *done = say("glean metal portfolio: %zu named journeys returned, %u light crossings, %u touch crossings, %u sound crossings\n",
                           names.n, crossings, crossings, crossings);
    if (!starts(bare.out, entry) || !strstr(bare.out, done) || strstr(bare.out, "glean metal journey: refused "))
        die("%s: the board refused or the uart return record is missing", dir);
    List observed = readback(bare.out, &names, "bare board");
    same(&expected, &observed, "bare board");
    printf("metal readback %s (%s, %u mib ram/%u mib arena/%u mib stack), %zu named journeys\n",
           name, board->name, board->ram, board->arena, board->stack, names.n);
    for (size_t i = 0; i < observed.n; ++i) puts(observed.v[i]);
    printf("said %s\nelf %s\n", sha_of(said.out, said.out_n), sha_file(image));
    fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc >= 4 && !strcmp(argv[1], "--host")) return glean_goes(argv[2], argc - 3, argv + 3);
    if (argc < 5) die("usage: metal glean clang linker qemu [--all | stock program ...]");
    if (atexit(close_board)) die("could not register board cleanup");
    mkdirs(".build/metal");
    const char *root = real(tempdir(".build/metal"));
    char *self = real(argv[0]);
    size_t completed = 0;
    printf("metal readback evidence %s\n", root);
    fflush(stdout);
    const int all = argc == 6 && !strcmp(argv[5], "--all");
    if (all || argc == 5) {
        for (size_t i = 0; i < sizeof corpus / sizeof *corpus; ++i) {
            if (!all && corpus[i].device) continue;
            one(corpus[i].name, corpus[i].board, corpus[i].device, root, self, argv + 1);
            ++completed;
        }
    } else for (int arg = 5; arg < argc; ++arg) {
        size_t i = 0;
        while (i < sizeof corpus / sizeof *corpus && strcmp(argv[arg], corpus[i].name)) ++i;
        if (i == sizeof corpus / sizeof *corpus) die("%s is outside the selected stock corpus", argv[arg]);
        one(corpus[i].name, corpus[i].board, corpus[i].device, root, self, argv + 1);
        ++completed;
    }
    if (all) printf("metal: glean booted with no system under it, %zu programs out and back, each returned\n", completed);
    else printf("metal readback: %zu selected stock programs returned\n", completed);
    return 0;
}
