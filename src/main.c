// The same process provides both the compiler ABI and the softspace session.
//
// a glean program is a .glean file, or a folder of them read in the order of their names as one text: worlds, laws, parts and
// journeys, and nothing else. it has no header and no main. what it imports
// is handed to the checker from here, and so is its last line, which says the worlds of the file, the laws of each and its journeys in
// the order they stand. asked to run, the program is handed as it was checked to the machine inside, which goes on its journeys.
// what follows the file is the machine's to read: the journeys to go on, and what stands for the device of each port.
#include <ctype.h>
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
extern int lean_main(int, char **);
extern int glean_main(int, char **);
extern int glean_source(int, char **);   // compiler/*.glean over the byte transport of tools/source.c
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
#include "library.inc"
#define LIBRARIES (sizeof libraries / sizeof *libraries)
static int library(const char *key, size_t n) {
    for (size_t i=0; i<LIBRARIES; i++)
        if (strlen(libraries[i].name)==n && !memcmp(key,libraries[i].name,n)) return (int)i;
    return -1;
}
static int catalogue(int argc,char **argv) {
    if (argc==2) {
        for (size_t i=0; i<LIBRARIES; i++) puts(libraries[i].name);
    } else if (argc==3 && library(argv[2],strlen(argv[2]))>=0) {
        fputs(libraries[library(argv[2],strlen(argv[2]))].text,stdout);
    } else { fprintf(stderr,"usage: glean --library [up|air|water|qbit|pbit]\n"); return 2; }
    return fflush(stdout)!=0;
}
static void append_text(Text *t, const char *s) { put(t,s,strlen(s)); }
static void list_item(Text *t, int i, const char *name, const char *suffix) {
    if (i) append_text(t,", ");
    append_text(t,name);
    append_text(t,suffix);
}
// the worlds of a file, the laws of each and its journeys, read past its comments and its strings: the line that speaks them as c (0), hands
// them to the machine (1) or says all of it as one program in c (2). nothing when no world has a law
static char *unquoted(const char *text, size_t n) {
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
    return seen;
}
// Resolve a use against installed, checked modules. Only the five compiled
// names may enter the setup. The input text keeps its byte and line positions.
static char *imports(const char *seen, int direct, int *linked) {
    int selected[LIBRARIES] = {0};
    if (direct >= 0) selected[direct]=1;
    for (const char *line=seen; line && *line; ) {
        const char *end=strchr(line,'\n');
        if (!end) end=line+strlen(line);
        const char *p=line;
        while (p<end && isspace((unsigned char)*p)) p++;
        if (end-p>3 && !strncmp(p,"use",3) && isspace((unsigned char)p[3])) {
            p+=3;
            while (p<end && isspace((unsigned char)*p)) p++;
            const char *q=p;
            while (q<end && named((unsigned char)*q)) q++;
            int k=library(p,(size_t)(q-p));
            if (k>=0) selected[k]=1;
        }
        line=*end ? end+1 : NULL;
    }
    Text t={0};
    const char *end=strchr(SETUP,']');
    put(&t,SETUP,(size_t)(end-SETUP));
    for (size_t i=0;i<LIBRARIES;i++) if (selected[i]) {
        append_text(&t,", {\"module\": \"glean.lib_");
        append_text(&t,libraries[i].name);
        append_text(&t,"\", \"importAll\": false, \"isExported\": true, \"isMeta\": false}");
        *linked=1;
    }
    append_text(&t,end);
    return t.s;
}
static char *speaks(char *seen, const char *text, size_t n, int how, int linked) {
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
                    if (linked || of[laws] >= 0) law[laws++] = name;
                }
            }
        }
        line = end + 1;
    }
    Text t = {0}; int spoken = 0;
    if (linked && (laws || journeys)) {
        append_text(&t,"glean_last% def main : IO Unit := glean.linked ");
        append_text(&t,how==0 ? "0 [" : how==1 ? "1 [" : "2 [");
        for (int i=0; i<worlds; i++) list_item(&t,i,world[i],"");
        append_text(&t,"] [");
        for (int i=0; i<laws; i++) list_item(&t,i,law[i],".c");
        append_text(&t,"] [");
        for (int i=0; i<journeys; i++) list_item(&t,i,journey[i],"");
        append_text(&t,"] [");
        for (int i=0; i<journeys; i++) list_item(&t,i,journey[i],".usedLaws");
        append_text(&t,"]");
        free(seen);
        return t.s;
    }
    if (how && laws) {
        const char *first = how == 1 ? "glean_last% def main : IO Unit := glean.said [" : "glean_last% def main : IO Unit := glean.speakAll [";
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
        const char *first = "glean_last% def main : IO Unit := glean.speak \"\" ", *next = " *> glean.speak \"\" ";
        put(&t, spoken ? next : first, strlen(spoken ? next : first)); spoken++;
        put(&t, world[w], strlen(world[w])); put(&t, " [", 2);
        for (int l = 0, first = 1; l < laws; l++) if (of[l] == w) { if (!first) put(&t, ", ", 2); first = 0; put(&t, law[l], strlen(law[l])); put(&t, ".c", 2); }
        put(&t, "]", 1);
    }
    free(seen);
    return t.s;
}
// a folder is a program too: what stands in it, in the order of the names. of a file whose name ends in .glean its text, and of a
// folder what stands in that folder, read the same way. a name that begins with a full stop is passed over
typedef struct { char *name; long first; } Part;         // a file of the program, named from the folder, and the line of the whole text it begins at
static Part *parts; static size_t nparts, room;
static int by_name(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
static int is_folder(const char *p) { struct stat st; return !stat(p, &st) && S_ISDIR(st.st_mode); }
static char **stands(const char *p, size_t *n) {         // the names that stand in a folder, in their order
    DIR *d = opendir(p); if (!d) return NULL;
    size_t have = 0, cap = 64; char **names = malloc(cap * sizeof *names); if (!names) exit(1);
    for (struct dirent *e; (e = readdir(d));) {
        if (e->d_name[0] == '.') continue;
        if (have == cap) { names = realloc(names, (cap *= 2) * sizeof *names); if (!names) exit(1); }
        names[have++] = strdup(e->d_name);
    }
    closedir(d); qsort(names, have, sizeof *names, by_name);
    *n = have; return names;
}
static int holds_glean(const char *p, int deep) {
    size_t n = 0; char **names = stands(p, &n); if (!names) return 0;
    int any = 0;
    for (size_t i = 0; i < n; i++) {
        char path[4096];
        if (!any && snprintf(path, sizeof path, "%s/%s", p, names[i]) < (int)sizeof path) any = is_folder(path) ? deep < 64 && holds_glean(path, deep + 1) : is_glean(names[i]);
        free(names[i]);
    }
    free(names); return any;
}
static int reads(Text *text, const char *path) {
    FILE *f = fopen(path, "rb"); if (!f) return 0;
    char part[65536]; size_t k;
    while ((k = fread(part, 1, sizeof part, f)) > 0) put(text, part, k);
    fclose(f);
    if (text->n && text->s[text->n - 1] != '\n') put(text, "\n", 1);
    return 1;
}
static int gathers(Text *text, const char *folder, const char *under, long *line, int deep) {
    char path[4096]; size_t n = 0; char **names = NULL;
    if (deep <= 64 && snprintf(path, sizeof path, "%s%s%s", folder, *under ? "/" : "", under) < (int)sizeof path) names = stands(path, &n);
    if (!names) { fprintf(stderr, "%s%s%s: it cannot be read\n", folder, *under ? "/" : "", under); return 0; }
    int good = 1;
    for (size_t i = 0; i < n; i++) {
        char name[4096], full[4096];
        if (snprintf(name, sizeof name, "%s%s%s", under, *under ? "/" : "", names[i]) >= (int)sizeof name || snprintf(full, sizeof full, "%s/%s", folder, name) >= (int)sizeof full) {
            if (good) fprintf(stderr, "%s/%s: it cannot be read\n", path, names[i]);
            good = 0;
        } else if (good && is_folder(full)) good = gathers(text, folder, name, line, deep + 1);
        else if (good && is_glean(names[i])) {
            if (nparts == room) { parts = realloc(parts, (room = room ? 2 * room : 64) * sizeof *parts); if (!parts) exit(1); }
            parts[nparts].name = strdup(name); parts[nparts++].first = *line;
            const size_t from = text->n;
            if (!reads(text, full)) { fprintf(stderr, "%s: it cannot be read\n", full); good = 0; }
            for (size_t c = from; c < text->n; c++) *line += text->s[c] == '\n';
        }
        free(names[i]);
    }
    free(names); return good;
}
// what the checker said of a place in a folder is said of the file the place is in: the line of the whole text becomes the line of
// its file, where it is said in words and where it is said as json
static size_t part_of(long line) { size_t i = nparts - 1; while (i > 0 && parts[i].first > line) i--; return i; }
static const char *finds(const char *from, const char *end, const char *what) {
    const size_t k = strlen(what);
    for (const char *p = from; p + k <= end; p++) if (!memcmp(p, what, k)) return p;
    return NULL;
}
static const char *placed(const char *p, const char *end, long *column, long *line) {      // {"column":C,"line":L} at p, and where it ends
    static const char a[] = "{\"column\":", b[] = ",\"line\":";
    char *q;
    if (p + sizeof a >= end || memcmp(p, a, sizeof a - 1) || !isdigit((unsigned char)p[sizeof a - 1])) return NULL;
    *column = strtol(p + sizeof a - 1, &q, 10);
    if (q + sizeof b >= end || memcmp(q, b, sizeof b - 1) || !isdigit((unsigned char)q[sizeof b - 1])) return NULL;
    *line = strtol(q + sizeof b - 1, &q, 10);
    return q < end && *q == '}' ? q + 1 : NULL;
}
static void said_where(const char *shown, const char *folder) {
    FILE *f = fopen(shown, "rb"); if (!f) return;
    Text all = {0}; char part[65536]; size_t k;
    put(&all, "", 0);
    while ((k = fread(part, 1, sizeof part, f)) > 0) put(&all, part, k);
    fclose(f);
    const size_t n = strlen(folder); const char *slash = n && folder[n - 1] == '/' ? "" : "/";
    for (size_t at = 0; at < all.n; ) {
        size_t end = at; while (end < all.n && all.s[end] != '\n') end++;
        if (end < all.n) end++;
        const char *s = all.s + at, *e = all.s + end, *pos, *after = NULL; char *rest; long line = 0, column = 0;
        if (end - at > n + 2 && !strncmp(s, folder, n) && s[n] == ':' && isdigit((unsigned char)s[n + 1]) && (line = strtol(s + n + 1, &rest, 10)) > 0 && *rest == ':') {
            const size_t i = part_of(line);
            printf("%s%s%s:%ld", folder, slash, parts[i].name, line - parts[i].first + 1);
            fwrite(rest, 1, (size_t)(e - rest), stdout);
        } else if (*s == '{' && (pos = finds(s, e, "\"pos\":{\"column\":")) && (after = placed(pos + 6, e, &column, &line)) && line > 0) {
            const size_t i = part_of(line); const long first = parts[i].first, past = i + 1 < nparts ? parts[i + 1].first - first + 1 : 0;
            const char *name = finds(s, e, "\"fileName\":\""), *till = finds(s, e, "\"endPos\":{\"column\":"), *tilled = NULL; long tc = 0, tl = 0;
            if (till) tilled = placed(till + 9, e, &tc, &tl);
            if (name) { name += 12; while (name < e && *name != '"') name += *name == '\\' && name + 1 < e ? 2 : 1; if (name >= e) name = NULL; }
            struct { const char *from, *to; int what; } change[3]; int changes = 0;
            if (tilled) { change[changes].from = till + 9; change[changes].to = tilled; change[changes++].what = 0; }
            if (name) { change[changes].from = change[changes].to = name; change[changes++].what = 1; }
            change[changes].from = pos + 6; change[changes].to = after; change[changes++].what = 2;
            for (int a = 1; a < changes; a++) for (int b = a; b > 0 && change[b].from < change[b - 1].from; b--) {
                const char *x = change[b].from; change[b].from = change[b - 1].from; change[b - 1].from = x;
                x = change[b].to; change[b].to = change[b - 1].to; change[b - 1].to = x;
                int w = change[b].what; change[b].what = change[b - 1].what; change[b - 1].what = w;
            }
            const char *p = s;
            for (int a = 0; a < changes; a++) {
                fwrite(p, 1, (size_t)(change[a].from - p), stdout); p = change[a].to;
                if (change[a].what == 2) printf("{\"column\":%ld,\"line\":%ld}", column, line - first + 1);
                else if (change[a].what == 0) { long l = tl - first + 1, c = tc; if (past && l > past) { l = past; c = 0; } printf("{\"column\":%ld,\"line\":%ld}", c, l); }
                else {
                    fputs(slash, stdout);
                    for (const unsigned char *c = (const unsigned char *)parts[i].name; *c; c++)
                        if (*c == '"' || *c == '\\') { putchar('\\'); putchar(*c); } else if (*c < 0x20) printf("\\u%04x", *c); else putchar(*c);
                }
            }
            fwrite(p, 1, (size_t)(e - p), stdout);
        } else fwrite(s, 1, (size_t)(e - s), stdout);
        at = end;
    }
    free(all.s); fflush(stdout);
}
static int kept = -1; static char shown[4096]; static const char *shown_of;
static void heard(void) {
    if (kept < 0) return;
    fflush(stdout); dup2(kept, 1); close(kept); kept = -1;
    said_where(shown, shown_of); unlink(shown);
}
// a program checked: printed with --law, sealed with --seal, gone on with --run, said whole in c with --whole, handed over with
// --said, its code said with --code, and otherwise only read, with whatever else was asked for passed on
static char said_file[4096];
static void unsaid(void) { if (*said_file) unlink(said_file); }
static int program(int argc, char **argv, int file) {
    int law = !strcmp(argv[1], "--law"), seal = !strcmp(argv[1], "--seal"), go = !strcmp(argv[1], "--run"), whole = !strcmp(argv[1], "--whole");
    const int said = !strcmp(argv[1], "--said");          // the program as it is handed to the machine, and not gone on
    const int coding = !strcmp(argv[1], "--code");        // the code the machine writes of its laws, said, and no journey gone on
    go |= said | coding;
    const int direct = argv[file][0]=='@' ? library(argv[file]+1,strlen(argv[file]+1)) : -1;
    const int folder = direct<0 && is_folder(argv[file]);
    Text text = {0};
    put(&text, "", 0);
    if (direct>=0) append_text(&text,libraries[direct].text);
    else if (!folder) { if (!reads(&text, argv[file])) { fprintf(stderr, "%s: it cannot be read\n", argv[file]); return 1; } }
    else { long line = 1; if (!gathers(&text, argv[file], "", &line, 0)) return 1; }
    char *seen=unquoted(text.s,text.n);
    int linked=0;
    char *setup_json=imports(seen,direct,&linked);
    if (law || seal || go || whole) {
        char *last = speaks(seen, text.s, text.n, go ? 1 : whole ? 2 : 0, linked);
        if (direct>=0) { text.n=0; text.s[0]=0; }
        if (!last) { fprintf(stderr, "%s: there is no law in it\n", argv[file]); return 1; }
        if (text.n && text.s[text.n - 1] != '\n') put(&text, "\n", 1);
        put(&text, last, strlen(last)); put(&text, "\n", 1);
        if (seal) setenv("GLEAN_SEAL", "1", 1);
    }
    else if (direct>=0) { free(seen); text.n=0; text.s[0]=0; }
    else free(seen);
    FILE *in = tmpfile(); const char *tmp = getenv("TMPDIR");
    if (go) {                               // what was checked is handed to the machine in a file of its own
        snprintf(said_file, sizeof said_file, "%s/glean-said-XXXXXX", tmp && *tmp ? tmp : "/tmp");
        int out = mkstemp(said_file); if (out < 0) { fprintf(stderr, "glean: no room to work in\n"); return 1; }
        close(out); atexit(unsaid); setenv("GLEAN_SAID", said_file, 1);
    }
    snprintf(setup_file, sizeof setup_file, "%s/glean-setup-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    int fd = mkstemp(setup_file);
    if (!in || fd < 0 || fwrite(text.s, 1, text.n, in) != text.n || fflush(in) || write(fd, setup_json, strlen(setup_json)) != (ssize_t)strlen(setup_json)) { fprintf(stderr, "glean: no room to work in\n"); return 1; }
    close(fd); atexit(forget);
    rewind(in); if (dup2(fileno(in), 0) < 0) return 1;
    lseek(0, 0, SEEK_SET);
    char **own = calloc((size_t)argc + 6, sizeof *own), setup[4200]; int n = 0;
    if (!own) return 1;
    snprintf(setup, sizeof setup, "--setup=%s", setup_file);
    own[n++] = argv[0]; own[n++] = "-DwarningAsError=true"; own[n++] = setup; own[n++] = "--stdin";
    if (law || seal || go || whole) own[n++] = "--run";
    if (go) own[n++] = argv[file];           // after the file stand the journeys to go on, and they are the machine's to read
    else for (int i = law || seal || whole ? 2 : 1; i < argc; i++) own[n++] = argv[i];
    if (folder) {                                         // what is said of a folder is heard first, so that each place can be said of its file
        fflush(stdout); kept = dup(1); shown_of = argv[file];
        snprintf(shown, sizeof shown, "%s/glean-shown-XXXXXX", tmp && *tmp ? tmp : "/tmp");
        int to = mkstemp(shown);
        if (kept < 0 || to < 0 || dup2(to, 1) < 0) { fprintf(stderr, "glean: no room to work in\n"); return 1; }
        close(to); atexit(heard);                           // the checker may leave without coming back here
    }
    int code = lean_main(n, own);
    forget(); *setup_file = 0;
    fflush(stdout);
    heard();
    if (said && !code) {                                // what was handed over is what a package carries: the machine needs nothing else
        FILE *f = fopen(said_file, "rb"); char b[65536]; size_t n;
        if (!f) { fprintf(stderr, "glean: what was said can not be read\n"); code = 1; }
        else { while ((n = fread(b, 1, sizeof b, f)) > 0) fwrite(b, 1, n, stdout); fclose(f); fflush(stdout); }
    } else if (coding && !code) code = glean_goes(said_file, argc > file + 1 ? 2 : 1, (char *[]){"--code", argc > file + 1 ? argv[file + 1] : NULL});
    else if (go && !code) code = glean_goes(said_file, argc - file - 1, argv + file + 1);
    unsaid(); *said_file = 0;
    return code;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "--library")) return catalogue(argc,argv);
    if (argc > 1 && !strcmp(argv[1], "--source")) return glean_source(argc - 1, argv + 1);
    // Preserve native startup for non-default runtime, resource and plugin flags.
    if (argc > 1 && !strcmp(argv[1], "--worker")) {
        for (int i = 2; i < argc; i++)
            if (argv[i][0] == '-' && (strncmp(argv[i], "-D", 2) || !argv[i][2]))
                return lean_main(argc, argv);
        return glean_main(argc, argv);
    }
    if (argc > 1 && (!strcmp(argv[1], "--session") || !strcmp(argv[1], "--batch") ||
                     !strcmp(argv[1], "--compile-batch")))
        return glean_main(argc, argv);
    if (argc > 1 && (!strcmp(argv[1], "--laws") || !strcmp(argv[1], "--graph"))) {
        // the suite and the graph are glean's own, and the glean they ask is this one unless another is named
        if (self()) setenv("GLEAN", self(), 0);
        return argv[1][2] == 'l' ? glean_laws(argc - 1, argv + 1) : glean_graph(argc - 1, argv + 1);
    }
    if (argc>=2) {
        int i = argc>2 && (!strcmp(argv[1],"--run") || !strcmp(argv[1],"--law") || !strcmp(argv[1],"--seal") ||
                           !strcmp(argv[1],"--said") || !strcmp(argv[1],"--code") || !strcmp(argv[1],"--whole")) ? 2 : 1;
        if (argv[i][0]=='@' && library(argv[i]+1,strlen(argv[i]+1))>=0) return program(argc,argv,i);
    }
    for (int i = 1; i < argc; i++)
        if (argv[i][0] != '-' && (is_glean(argv[i]) || (is_folder(argv[i]) && holds_glean(argv[i], 0)))) return program(argc, argv, i);
    if (argc > 2 && (!strcmp(argv[1], "--law") || !strcmp(argv[1], "--seal"))) {
        // A law is checked like any other file. What it then prints is its c, out and back, or its seal: what it is made of.
        if (argv[1][2] == 's') setenv("GLEAN_SEAL", "1", 1);
        char **own = calloc((size_t)argc + 2, sizeof *own);
        if (!own) return 1;
        own[0] = argv[0]; own[1] = "-DwarningAsError=true"; own[2] = "--run";
        memcpy(own + 3, argv + 2, (size_t)(argc - 2) * sizeof *own);
        return lean_main(argc + 1, own);
    }
    if (argc > 1 && !strcmp(argv[1], "--glean-version")) {
        puts("glean 0.14.0 / Lean 4.35.0");
        return 0;
    }
    if (argc > 1 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
        puts("glean 0.14.0\n  FILE.glean         check a program: its worlds, its laws, its parts and its journeys"
             "\n  --library [NAME]    list built-in libraries or print the checked source of one"
             "\n  --run @NAME         run the journeys in up, air, water, qbit or pbit"
             "\n  FOLDER             a program in several files: every .glean file in the folder and in the folders in it, in the order of the names"
             "\n  --run FILE.glean [JOURNEY...]   check it and go on its journeys, out and back, on the page and the bank"
             "\n      --light FILM --sound TAPE --touch GLASS   what stands for the device of each port the program stands on"
             "\n      --walked           its laws are walked step by step"
             "\n      --coded            its laws are done as the machine's own code, or the run is refused"
             "\n  --source FILE|FOLDER    keep the source bytes and their marks on stdout"
             "\n      --pack FILE|FOLDER   write the source frames instead"
             "\n      --frames | --restore  read frames from stdin, or check the marks and recover the input"
             "\n  --code FILE.glean [OUT]   check it and say the code the machine writes of its laws: how many bytes each law is, where the"
             "\n                     code of each step begins and where each address stands. OUT keeps the bytes"
             "\n  --said FILE.glean  check it and print it as it is handed to the machine"
             "\n  --law FILE.glean   check it and print its laws as c, out and back"
             "\n  --whole FILE.glean check it and say all of it as one program in c"
             "\n  --seal FILE.glean  check it and say what its world is made of"
             "\n  --laws FOLDER [NAME...]   every program of a folder through its phases"
             "\n  --graph GRAPH.json [--write FILE.md] [--only ID,ID] [--refuses]   what a graph has done, worked out"
             "\n  --batch FILE...    check independent modules in input order"
             "\n  --compile-batch DIR FILE...   compile independent modules into a new directory"
             "\n  --session FILE     check and revisit revisions over JSON lines\n");
        fflush(stdout);
    }
    return lean_main(argc, argv);
}
