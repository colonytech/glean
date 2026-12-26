#include "tool.h"
#include "../src/package.h"
#include <libgen.h>

static char *scratch;
static char *frame_path;
static char *linked_path;

static void tidy(void) {
    if (frame_path) unlink(frame_path);
    if (linked_path) unlink(linked_path);
    if (scratch) rmdir(scratch);
}

static void copy_frame(const char *input) {
    FILE *source = fopen(input, "rb");
    if (!source) die("%s: %s", input, strerror(errno));
    FILE *frame = fopen(frame_path, "wb");
    if (!frame || fwrite(GLEAN_PACKAGE_MAGIC, 1, glean_package_prefix, frame) != glean_package_prefix)
        die("%s: %s", frame_path, strerror(errno));

    unsigned char buffer[65536];
    int present = 0;
    size_t count;
    while ((count = fread(buffer, 1, sizeof buffer, source)) != 0) {
        present = 1;
        if (memchr(buffer, 0, count)) die("%s: checked program has an embedded nul", input);
        if (fwrite(buffer, 1, count, frame) != count) die("%s: %s", frame_path, strerror(errno));
    }
    if (ferror(source)) die("%s: %s", input, strerror(errno));
    fclose(source);
    if (!present) die("%s: checked program is empty", input);
    if (fputc(0, frame) == EOF || fclose(frame)) die("%s: %s", frame_path, strerror(errno));
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: package machine.a program.said executable\n", stderr);
        return 2;
    }
    char *machine = real(argv[1]);
    const char *input = argv[2];
    const char *output = argv[3];
    if (is_there(output)) die("%s: output already exists", output);
    char *parent = dirname(copy_of(output));
    if (atexit(tidy)) die("cannot register package cleanup");
    scratch = tempdir(parent);
    frame_path = at_path(scratch, "program");
    linked_path = at_path(scratch, "executable");
    copy_frame(input);

#ifdef __aarch64__
    char *arch = "arm64";
#else
    char *arch = "x86_64";
#endif
    char *sdk = asked(ARGV("/usr/bin/xcrun", "--sdk", "macosx", "--show-sdk-path"), NULL);
    char *version = asked(ARGV("/usr/bin/xcrun", "--sdk", "macosx", "--show-sdk-version"), NULL);
    char *deployment = getenv("MACOSX_DEPLOYMENT_TARGET");
    if (!deployment || !*deployment) deployment = version;
    Ran result = run(ARGV("/usr/bin/xcrun", "--sdk", "macosx", "ld", "-arch", arch,
        "-platform_version", "macos", deployment, version, "-syslibroot", sdk, "-adhoc_codesign",
        "-sectcreate", "__TEXT", "__glean", frame_path, "-u", "_main", machine,
        "-lSystem", "-o", linked_path), (How){0});
    if (result.code) die("package linker exited %d: %s", result.code, result.err);
    if (result.err_n) fwrite(result.err, 1, result.err_n, stderr);
    if (renameatx_np(AT_FDCWD, linked_path, AT_FDCWD, output, RENAME_EXCL))
        die("%s: %s", output, strerror(errno));
    puts(output);
    return 0;
}
