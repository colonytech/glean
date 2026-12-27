// alone: glean with nothing beside it.
//
// a whole glean is made under .build/glean of real files and no links: the program, the libraries it checks with, and what the
// printed c of a whole program stands on. it is then moved to another place, and every program of the examples that has a
// journey is checked and run by it there with an empty environment: no path, no home, no lean and no c compiler to be found.
#include "tool.h"

static size_t files; static long long bytes;
// one file into the whole: the same file under another name where the two stand on one disk, and a copy where they do not
static void carry(const char *from, const char *to) {
    char *is_ = real(from);
    unlink(to);
    if (link(is_, to)) copy_file(is_, to);
    files++; bytes += size_of(to);
}
// what the checker reads of a checked library. the build tool's own modules, the editor's indexes and the archives stay behind
static int read_by_glean(const char *name) { return ends(name, ".olean") || ends(name, ".olean.server") || ends(name, ".olean.private") || ends(name, ".ir") || ends(name, ".ir.sig"); }
// the libraries the program was linked to, every one of them: on a mac that is the build tool's too
static int shared(const char *name) { return starts(name, "lib") && strstr(name, "shared") && (ends(name, ".so") || ends(name, ".dylib")); }
static void carry_tree(const char *from, const char *to, int top) {
    mkdirs(to);
    List l = listdir(from);
    for (size_t i = 0; i < l.n; i++) {
        char *a = at_path(from, l.v[i]), *b = at_path(to, l.v[i]);
        if (top && (starts(l.v[i], "Lake.") || starts(l.v[i], "LakeMain.") || !strcmp(l.v[i], "Lake"))) continue;
        if (is_dir(a)) carry_tree(a, b, 0);
        else if (read_by_glean(l.v[i]) || (top && shared(l.v[i]))) carry(a, b);
    }
}
static void no_link(const char *path) {
    if (is_link(path)) die("alone: %s is a link, and the whole of glean has none", path);
    if (is_dir(path)) { List l = listdir(path); for (size_t i = 0; i < l.n; i++) no_link(at_path(path, l.v[i])); }
}

int main(void) {
    char *root = real("."), *tool = at_path(root, ".build/toolchain"), *whole = at_path(root, ".build/glean");
    if (!is_file(at_path(tool, "bin/glean"))) die("alone: build glean first");
    rmtree(whole); mkdirs(at_path(whole, "bin"));
    carry(at_path(tool, "bin/glean"), at_path(whole, "bin/glean")); chmod(at_path(whole, "bin/glean"), 0755);
    carry_tree(at_path(tool, "lib/lean"), at_path(whole, "lib/lean"), 1);
    carry_tree(at_path(tool, "lib/glean"), at_path(whole, "lib/glean"), 0);
    carry(at_path(tool, "lib/glean/nest.h"), at_path(whole, "lib/glean/nest.h")); carry(at_path(tool, "lib/glean/glean_machine.inc"), at_path(whole, "lib/glean/glean_machine.inc"));
    no_link(whole);
    // another place, and nothing around
    char *away = tempdir(at_path(root, ".build")), *there = at_path(away, "glean");
    if (rename(whole, there)) die("alone: %s", strerror(errno));
    Re *goes = own("^journey\\s+\\w+", 1);
    List all = listdir("examples"); int programs = 0, bad = 0;
    for (size_t i = 0; i < all.n; i++) {
        char *file = at_path(at_path(root, "examples"), all.v[i]);
        if (all.v[i][0] == '.' || starts(all.v[i], "refused") || !is_program(file)) continue;
        char *text = program_text(file);
        if (!text || !matches(goes, text)) continue;
        Ran r = run(ARGV(at_path(there, "bin/glean"), "--run", file), (How){.cwd = away, .bare = 1});
        List said = lines(strip(r.out)); int back = !r.code && said.n >= 2 && starts(said.v[said.n - 1], "the machine: ");
        for (size_t k = 0; k + 1 < said.n; k++) back &= ends(said.v[k], ", returned");
        if (!back) { bad++; printf("%s did not go out and back alone\n%s%s", all.v[i], r.out, r.err); }
        programs++;
    }
    // The installed reader resolves all five modules in a fresh directory.
    Ran joined = run(ARGV(at_path(there, "bin/glean"), "--run", at_path(root, "law/library/joined.glean"), "--coded"),
                     (How){.cwd=away, .bare=1, .seconds=600});
    if (joined.code || !strstr(joined.out, "composed: 5 instructions, seen 213bda5bd697ebbf, returned")) {
        bad++;
        printf("the joined law did not return alone\n%s%s", joined.out, joined.err);
    }
    if (rename(there, whole)) die("alone: %s", strerror(errno));
    rmdir(away);
    if (bad || !programs) return 1;
    printf("the whole of glean: %zu files, %s bytes, no link among them, under .build/glean\n", files, commas(bytes));
    printf("alone: %d programs checked and run with nothing on the path but glean\n", programs);
    return 0;
}
