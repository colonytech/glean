#define _POSIX_C_SOURCE 200809L
// The same process provides both the compiler ABI and the softspace session.
//
// a glean program is a .glean file: worlds, laws, parts and journeys, and nothing else. it has no header and no main. what it imports
// is handed to the checker from here, and so is its last line, which says the worlds of the file, the laws of each and its journeys in
// the order they stand. asked to run, the program is handed as it was checked to the machine inside, which goes on its journeys.
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
extern int lean_main(int, char **);
extern int glean_main(int, char **);
extern int glean_laws(int, char **);     // tools/law.c: every program of a folder through its phases
extern int glean_graph(int, char **);    // tools/graph.c: what a graph has done, worked out
extern int glean_goes(const char *, int, char **);     // src/machine.c: the journeys of a program, out and back on the page and the bank
#ifdef __APPLE__
#include <mach-o/dyld.h>
static const char *self(void) { static char p[4096], r[4096]; uint32_t n = sizeof p; return _NSGetExecutablePath(p, &n) ? NULL : realpath(p, r); }
#else
static const char *self(void) { static char r[4096]; ssize_t n = readlink("/proc/self/exe", r, sizeof r - 1); if (n < 0) return NULL; r[n] = 0; return r; }
#endif

static const char SETUP[] = "{\"name\": \"program\", \"isModule\": false, \"imports\": [{\"module\": \"glean.speak\", \"importAll\": false, \"isExported\": true, \"isMeta\": false}], "
                            "\"importArts\": {}, \"dynlibs\": [], \"plugins\": [], \"options\": {}}\n";
static char setup_file[4096];
static void forget(void) { if (*setup_file) unlink(setup_file); }
static int is_glean(const char *p) { size_t n = strlen(p); return n > 6 && !strcmp(p + n - 6, ".glean"); }
static int named(unsigned char c) { return isalnum(c) || c == '_' || c == '\'' || c >= 0x80; }

typedef struct { char *s; size_t n, cap; } Text;
static void put(Text *t, const char *s, size_t n) {
    if (t->n + n + 1 > t->cap) { t->cap = (t->n + n + 1) * 2; t->s = realloc(t->s, t->cap); if (!t->s) exit(1); }
    memcpy(t->s + t->n, s, n); t->n += n; t->s[t->n] = 0;
}
// the worlds of a file, the laws of each and its journeys, read past its comments and its strings: the line that speaks them as c (0), hands
// them to the machine (1) or says all of it as one program in c (2). nothing when no world has a law
static char *speaks(const char *text, size_t n, int how) {
    char *seen = malloc(n + 1); if (!seen) exit(1);
    memcpy(seen, text, n + 1);
    for (size_t i = 0; i < n; ) {                      // comments and strings become spaces, and every line keeps its place
        if (seen[i] == '"') { for (i++; i < n && seen[i] != '"'; i++) { if (seen[i] == '\\' && i + 1 < n) seen[i++] = ' '; if (seen[i] != '\n') seen[i] = ' '; } i++; }
        else if (seen[i] == '-' && i + 1 < n && seen[i + 1] == '-') { while (i < n && seen[i] != '\n') seen[i++] = ' '; }
        else if (seen[i] == '/' && i + 1 < n && seen[i + 1] == '-') {
            int depth = 0;
            do {
                if (i + 1 < n && seen[i] == '/' && seen[i + 1] == '-') { depth++; seen[i] = seen[i + 1] = ' '; i += 2; }
                else if (i + 1 < n && seen[i] == '-' && seen[i + 1] == '/') { depth--; seen[i] = seen[i + 1] = ' '; i += 2; }
                else { if (seen[i] != '\n') seen[i] = ' '; i++; }
            } while (depth && i < n);
        } else i++;
    }
    char *world[256], *law[4096], *journey[1024]; int of[4096], worlds = 0, laws = 0, journeys = 0;
    for (size_t line = 0; line < n; ) {
        size_t end = line; while (end < n && seen[end] != '\n') end++;
        size_t p = line; while (p < end && (seen[p] == ' ' || seen[p] == '\t')) p++;
        int margin = 1; for (size_t q = line; q < p; q++) if (text[q] != ' ' && text[q] != '\t') margin = 0;      // a command stands at the margin, or after a comment that closed on its line
        int is_world = end - p > 6 && !strncmp(seen + p, "world ", 6), is_law = end - p > 4 && !strncmp(seen + p, "law ", 4), is_journey = end - p > 8 && !strncmp(seen + p, "journey ", 8);
        if ((is_world || is_law || is_journey) && (p == line || !margin)) {
            size_t a = p + (is_world ? 6 : is_law ? 4 : 8); while (a < end && seen[a] == ' ') a++;
            size_t b = a; while (b < end && named((unsigned char)seen[b])) b++;
            char *name = malloc(b - a + 1); if (!name) exit(1);
            memcpy(name, seen + a, b - a); name[b - a] = 0;
            if (is_world && b > a && worlds < 256) world[worlds++] = name;
            else if (is_journey && b > a && journeys < 1024) journey[journeys++] = name;
            else if (is_law && b > a && laws < 4096) {
                if (b < end && seen[b] == '(') { while (b < end && seen[b] != ')') b++; if (b < end) b++; }
                while (b < end && seen[b] == ' ') b++;
                if (end - b > 3 && !strncmp(seen + b, "of ", 3)) {
                    size_t c = b + 3; while (c < end && seen[c] == ' ') c++;
                    size_t d = c; while (d < end && named((unsigned char)seen[d])) d++;
                    of[laws] = -1; for (int w = 0; w < worlds; w++) if (strlen(world[w]) == d - c && !strncmp(world[w], seen + c, d - c)) of[laws] = w;
                    if (of[laws] >= 0) law[laws++] = name;
                }
            }
        }
        line = end + 1;
    }
    Text t = {0}; int spoken = 0;
    if (how && laws) {
        const char *first = how == 1 ? "def main : IO Unit := glean.said [" : "def main : IO Unit := glean.speakAll [";
        put(&t, first, strlen(first));
        for (int w = 0; w < worlds; w++) { if (w) put(&t, ", ", 2); put(&t, world[w], strlen(world[w])); }
        put(&t, "] [", 3);
        for (int l = 0; l < laws; l++) { if (l) put(&t, ", ", 2); put(&t, law[l], strlen(law[l])); put(&t, ".c", 2); }
        put(&t, "] [", 3);
        for (int j = 0; j < journeys; j++) { if (j) put(&t, ", ", 2); put(&t, journey[j], strlen(journey[j])); }
        put(&t, "]", 1);
        free(seen);
        return t.s;
    }
    for (int w = 0; w < worlds; w++) {
        int any = 0; for (int l = 0; l < laws; l++) any |= of[l] == w;
        if (!any) continue;
        const char *first = "def main : IO Unit := glean.speak \"\" ", *next = " *> glean.speak \"\" ";
        put(&t, spoken ? next : first, strlen(spoken ? next : first)); spoken++;
        put(&t, world[w], strlen(world[w])); put(&t, " [", 2);
        for (int l = 0, first = 1; l < laws; l++) if (of[l] == w) { if (!first) put(&t, ", ", 2); first = 0; put(&t, law[l], strlen(law[l])); put(&t, ".c", 2); }
        put(&t, "]", 1);
    }
    free(seen);
    return t.s;
}
// a .glean file checked: printed with --law, sealed with --seal, gone on with --run, said whole in c with --whole, and otherwise only
// read, with whatever else was asked for passed on
static char said_file[4096];
static void unsaid(void) { if (*said_file) unlink(said_file); }
static int program(int argc, char **argv, int file) {
    int law = !strcmp(argv[1], "--law"), law_cuda = !strcmp(argv[1], "--law-cuda"), seal = !strcmp(argv[1], "--seal"), go = !strcmp(argv[1], "--run"), whole = !strcmp(argv[1], "--whole");
    int emit = law || law_cuda || seal || go || whole;
    if (law_cuda) setenv("GLEAN_CUDA", "1", 1);
    int opt_end = emit ? 2 : 1;
    if (law || law_cuda || seal || whole) {
        while (opt_end < file) {
            if (!strcmp(argv[opt_end], "--opt")) { setenv("GLEAN_OPT", "1", 1); opt_end += 1; }
            else if (!strcmp(argv[opt_end], "--cuda-occ")) { setenv("GLEAN_CUDA_OCC", "1", 1); opt_end += 1; }
            else if (!strcmp(argv[opt_end], "--seal-out") && opt_end + 1 < file) { setenv("GLEAN_SEAL_OUT", argv[opt_end + 1], 1); opt_end += 2; }
            else if (!strcmp(argv[opt_end], "--opt-vault") && opt_end + 1 < file) { setenv("GLEAN_OPT", "1", 1); setenv("GLEAN_OPT_VAULT", argv[opt_end + 1], 1); opt_end += 2; }
            else if (!strcmp(argv[opt_end], "--export-ir") && opt_end + 1 < file) { setenv("GLEAN_EXPORT_IR", argv[opt_end + 1], 1); opt_end += 2; }
            else break;
        }
    }
    FILE *f = fopen(argv[file], "rb"); if (!f) { fprintf(stderr, "%s: it cannot be read\n", argv[file]); return 1; }
    Text text = {0}; char part[65536]; size_t k;
    put(&text, "", 0);
    while ((k = fread(part, 1, sizeof part, f)) > 0) put(&text, part, k);
    fclose(f);
    if (emit) {
        char *last = speaks(text.s, text.n, go ? 1 : whole ? 2 : 0);
        if (!last) { fprintf(stderr, "%s: there is no law in it\n", argv[file]); return 1; }
        if (text.n && text.s[text.n - 1] != '\n') put(&text, "\n", 1);
        put(&text, last, strlen(last)); put(&text, "\n", 1);
        if (seal) setenv("GLEAN_SEAL", "1", 1);
    }
    FILE *in = tmpfile(); const char *tmp = getenv("TMPDIR");
    if (go) {                               // what was checked is handed to the machine in a file of its own
        snprintf(said_file, sizeof said_file, "%s/glean-said-XXXXXX", tmp && *tmp ? tmp : "/tmp");
        int out = mkstemp(said_file); if (out < 0) { fprintf(stderr, "glean: no room to work in\n"); return 1; }
        close(out); atexit(unsaid); setenv("GLEAN_SAID", said_file, 1);
    }
    snprintf(setup_file, sizeof setup_file, "%s/glean-setup-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    int fd = mkstemp(setup_file);
    if (!in || fd < 0 || fwrite(text.s, 1, text.n, in) != text.n || fflush(in) || write(fd, SETUP, sizeof SETUP - 1) != (ssize_t)(sizeof SETUP - 1)) { fprintf(stderr, "glean: no room to work in\n"); return 1; }
    close(fd); atexit(forget);
    rewind(in); if (dup2(fileno(in), 0) < 0) return 1;
    lseek(0, 0, SEEK_SET);
    char **own = calloc((size_t)argc + 6, sizeof *own), setup[4200]; int n = 0;
    if (!own) return 1;
    snprintf(setup, sizeof setup, "--setup=%s", setup_file);
    own[n++] = argv[0]; own[n++] = "-DwarningAsError=true"; own[n++] = setup; own[n++] = "--stdin";
    if (emit) own[n++] = "--run";
    if (go) own[n++] = argv[file];           // after the file stand the journeys to go on, and they are the machine's to read
    else for (int i = (law || law_cuda || seal || whole) ? opt_end : 1; i < argc; i++) own[n++] = argv[i];
    int code = lean_main(n, own);
    forget(); *setup_file = 0;
    fflush(stdout);
    if (go && !code) code = glean_goes(said_file, argc - file - 1, argv + file + 1);
    unsaid(); *said_file = 0;
    return code;
}

int main(int argc, char **argv) {
    // Preserve native startup for non-default runtime, resource and plugin flags.
    if (argc > 1 && !strcmp(argv[1], "--worker")) {
        for (int i = 2; i < argc; i++)
            if (argv[i][0] == '-' && (strncmp(argv[i], "-D", 2) || !argv[i][2]))
                return lean_main(argc, argv);
        return glean_main(argc, argv);
    }
    if (argc > 1 && (!strcmp(argv[1], "--session") || !strcmp(argv[1], "--batch") ||
                     !strcmp(argv[1], "--compile-batch") || !strcmp(argv[1], "--compile-dag") ||
                     !strcmp(argv[1], "--law-batch")))
        return glean_main(argc, argv);
    if (argc > 1 && (!strcmp(argv[1], "--laws") || !strcmp(argv[1], "--graph"))) {
        // the suite and the graph are glean's own, and the glean they ask is this one unless another is named
        if (self()) setenv("GLEAN", self(), 0);
        return argv[1][2] == 'l' ? glean_laws(argc - 1, argv + 1) : glean_graph(argc - 1, argv + 1);
    }
    for (int i = 1; i < argc; i++) {
        if ((!strcmp(argv[i], "--seal-out") || !strcmp(argv[i], "--opt-vault") || !strcmp(argv[i], "--export-ir")) && i + 1 < argc) { i++; continue; }
        if (argv[i][0] != '-' && is_glean(argv[i])) return program(argc, argv, i);
    }
    if (argc > 2 && (!strcmp(argv[1], "--law") || !strcmp(argv[1], "--seal") || !strcmp(argv[1], "--law-cuda"))) {
        // A law is checked like any other file. What it then prints is its c, out and back, or its seal: what it is made of.
        int start = 2;
        if (!strcmp(argv[1], "--seal")) {
            setenv("GLEAN_SEAL", "1", 1);
        } else if (!strcmp(argv[1], "--law-cuda")) {
            setenv("GLEAN_CUDA", "1", 1);
        }
        while (start < argc) {
            if (!strcmp(argv[start], "--opt")) {
                setenv("GLEAN_OPT", "1", 1);
                start += 1;
            } else if (!strcmp(argv[start], "--cuda-occ")) {
                setenv("GLEAN_CUDA_OCC", "1", 1);
                start += 1;
            } else if (!strcmp(argv[start], "--seal-out") && start + 1 < argc) {
                setenv("GLEAN_SEAL_OUT", argv[start + 1], 1);
                start += 2;
            } else if (!strcmp(argv[start], "--opt-vault") && start + 1 < argc) {
                setenv("GLEAN_OPT", "1", 1);
                setenv("GLEAN_OPT_VAULT", argv[start + 1], 1);
                start += 2;
            } else if (!strcmp(argv[start], "--export-ir") && start + 1 < argc) {
                setenv("GLEAN_EXPORT_IR", argv[start + 1], 1);
                start += 2;
            } else {
                break;
            }
        }
        int rem = argc - start;
        if (rem <= 0 || rem > 60) return 1;
        char *own[64];
        own[0] = argv[0]; own[1] = "-DwarningAsError=true"; own[2] = "--run";
        memcpy(own + 3, argv + start, (size_t)rem * sizeof *own);
        own[rem + 3] = NULL;
        return lean_main(rem + 3, own);
    }
    if (argc > 1 && !strcmp(argv[1], "--glean-version")) {
        puts("glean 0.10.1 / Lean 4.35.0");
        return 0;
    }
    if (argc > 1 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
        puts("glean 0.10.1\n  FILE.glean         check a program: its worlds, its laws, its parts and its journeys"
             "\n  --run FILE.glean [JOURNEY...]   check it and go on its journeys, out and back, on the page and the bank"
             "\n  --law [--opt] [--cuda-occ] [--seal-out S] FILE   check it and print its laws as c, out and back"
             "\n  --law-cuda [--opt] [--cuda-occ] [--seal-out S] FILE   print laws with portable sm_75/sm_86 CUDA kernels"
             "\n  --whole FILE.glean check it and say all of it as one program in c"
             "\n  --seal FILE        check it and say what its world is made of"
             "\n  --laws FOLDER [NAME...]   every program of a folder through its phases"
             "\n  --law-batch DIR [--seal] FILE...  check and print a folder of laws sharing one header"
             "\n  --graph GRAPH.json [--write FILE.md] [--only ID,ID] [--refuses]   what a graph has done, worked out"
             "\n  --batch [-j N] [-D...] FILE...    check independent modules in input order"
             "\n  --compile-batch DIR [-j N] [-D...] FILE...   compile independent modules into a new directory"
             "\n  --compile-dag DIR [-j N] [-D...] FILE...     compile a module dependency dag in wavefronts"
             "\n  --session FILE     check and revisit revisions over JSON lines\n");
        fflush(stdout);
    }
    return lean_main(argc, argv);
}
