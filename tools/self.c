// The seed runs the compiler's entry law once through the reversible ports.
// Each successor packs its own sources and emits its successor directly.
#include "tool.h"

enum { plane = 256, capacity = 32768 * plane };
static char *work;

static void clean(void) { rmtree(work); }

static Ran invoke(char *const args[], const char *input, size_t n) {
    Ran r = run(args, (How){.cwd=work, .bare=1, .input=input, .input_n=n, .seconds=3600});
    if (r.code) die("self: %s %s returned %d: %s", args[0], args[1], r.code, r.err);
    return r;
}

static char *signed_copy(char *name, char *id, const char *data, size_t n) {
    char *path = at_path(work, name);
    if (n < 32 || memcmp(data, "\xcf\xfa\xed\xfe\x0c\x00\x00\x01\x00\x00\x00\x00\x02\x00\x00\x00", 16))
        die("self: expected an arm64 executable for %s", name);
    spit(path, data, n);
    if (chmod(path, 0700)) die("self: %s: %s", path, strerror(errno));
    invoke(ARGV("/usr/bin/codesign", "-s", "-", "--timestamp=none", "-i", id, path), NULL, 0);
    invoke(ARGV("/usr/bin/codesign", "--verify", "--strict", path), NULL, 0);
    return path;
}

// The adapter takes the length as a little-endian word, then the packed sources.
// Both halves of its film carry the same planes, in opposite order.
static char *origin(char *seed, Ran packed, size_t *size) {
    char *boot = at_path(work, "compiler"), *touch = at_path(work, "touch"), *light = at_path(work, "light");
    copy_tree("standalone/source/core", boot);
    copy_file("standalone/bootstrap/emit.glean", at_path(boot, "99-port.glean"));
    if (packed.out_n < 12 || memcmp(packed.out, "GSF1", 4) || packed.out_n > capacity - 8)
        die("self: the bootstrap needs a GSF1 stream of at most %d bytes", capacity - 8);
    unsigned char *input = need(capacity);
    for (int i = 0; i < 8; i++) input[i] = (unsigned char)((uint64_t)packed.out_n >> (8*i));
    memcpy(input + 8, packed.out, packed.out_n);
    spit(touch, input, capacity);
    Ran seed_run = invoke(ARGV(seed, "--run", boot, "emit_compiler", "--touch", touch, "--light", light, "--coded"), NULL, 0);
    if (!matches(own("^emit_compiler: [0-9]+ instructions, seen [0-9a-f]{16}, returned$", 1), seed_run.out) ||
        !matches(own("^the machine: .* and 0 of them were wrong$", 1), seed_run.out) ||
        !matches(own("^the laws: [1-9][0-9]* done as the machine's own code, [1-9][0-9]* bytes for arm64$", 1), seed_run.out) ||
        !matches(own("^the ports: light crossed 65536 times and gave 16777216 bytes, sound crossed 0 times and gave 0 bytes, touch crossed 65536 times and gave [0-9]+ instructions$", 1), seed_run.out))
        die("self: the seed did not return through the ports\n%s", seed_run.out);
    size_t count;
    char *back = slurp(touch, &count);
    if (!back || count != capacity || memcmp(back, input, capacity)) die("self: the seed changed the source");
    free(back);
    free(input);
    char *film = slurp(light, &count);
    if (!film || count != 2 * capacity) die("self: incomplete film");
    for (size_t i = 0; i < capacity; i += plane)
        if (memcmp(film + i, film + count - i - plane, plane)) die("self: light differs at plane %zu", i / plane);
    uint64_t length = 0;
    for (int i = 0; i < 8; i++) length |= (uint64_t)(unsigned char)film[i] << (8*i);
    if (!length || length > capacity - 8) die("self: invalid bootstrap length");
    for (size_t i = 8 + length; i < capacity; i++) if (film[i]) die("self: nonzero bootstrap padding");
    *size = (size_t)length;
    return film + 8;
}

int main(int argc, char **argv) {
    if (argc != 2) die("usage: self seed");
#if !defined(__APPLE__) || !defined(__aarch64__)
    die("self: the native compiler targets arm64 macOS");
#endif
    char *seed = real(argv[1]), *source = real("standalone/source");
    mkdirs(".build/native");
    work = tempdir(".build/native");
    atexit(clean);
    Ran packed = invoke(ARGV(seed, "--source", "--pack", source), NULL, 0);
    List members = found(source, "**/*.glean");
    if (!members.n || !strstr(packed.err, say(" members=%zu ", members.n))) die("self: source count differs");
    size_t size;
    char *image = origin(seed, packed, &size);
    char *id = "org.glean.bootstrap";
    char *compiler = signed_copy("seed", id, image, size);
    for (int generation = 1; generation <= 2; generation++) {
        Ran input = invoke(ARGV(compiler, "--source", "--pack", source), NULL, 0);
        if (input.out_n != packed.out_n || memcmp(input.out, packed.out, packed.out_n))
            die("self: generation %d packed different source bytes", generation);
        Ran next = invoke(ARGV(compiler, "--build-self", "aarch64-apple-darwin"), input.out, input.out_n);
        if (next.out_n != size || memcmp(next.out, image, size))
            die("self: generation %d differs from the independent build", generation);
        compiler = signed_copy(generation == 1 ? "first" : "glean", id, next.out, next.out_n);
    }
    Ran app = invoke(ARGV(compiler, "--compile", real("standalone/checks/orbit.glean")), NULL, 0);
    char *orbit = signed_copy("orbit", "org.glean.orbit", app.out, app.out_n);
    Ran cycle = invoke(ARGV(orbit, "cycle"), NULL, 0);
    if (!matches(own("^cycle: 24 instructions, seen 70b4457f68c418b3, returned$", 1), cycle.out))
        die("self: orbit did not return\n%s", cycle.out);
    if (rename(compiler, ".build/native/glean")) die("self: install: %s", strerror(errno));
    printf("self: glean built by glean from %zu glean files, the same bytes twice\n", members.n);
    return 0;
}
