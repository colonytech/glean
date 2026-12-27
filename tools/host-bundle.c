// Check the same sources once. Every target carries these exact glean-v2 frames.
#include "tool.h"
#include "../src/package.h"

static const char *programs[] = {
    "asks", "braid", "bridge", "cursor", "exact", "fall", "far", "heap", "kinds", "lent",
    "lives", "machine", "nest", "one", "ring", "shared", "stage", "wave", "quantum"
};

int main(int argc, char **argv) {
    if (argc != 3) die("usage: host-bundle glean build-directory");
    Buf manifest = {0}, table = {0};
    // A source archive and a checkout identify the same compiler and laws.
    List files = {0};
    const char *dirs[] = {"src","tools","compiler","examples","library","law","stack","proofs/lean",NULL};
    for (size_t i=0; dirs[i]; i++) found_all(dirs[i],dirs[i],&files);
    push(&files,"makefile");
    push(&files,"architecture-lock.json");
    push(&files,"lean-toolchain");
    sort(&files);
    for (size_t i=0; i<files.n; i++) {
        if (is_dir(files.v[i])) continue;
        char *sha = sha_file(files.v[i]);
        if (!sha) die("missing source: %s",files.v[i]);
        addf(&manifest,"%s %s\n",sha,files.v[i]);
    }
    char *cursor = sha_file(at_path(argv[2],"glean_machine.inc"));
    if (!cursor) die("build the machine first");
    addf(&manifest,"%s machine cursor\n",cursor);
    size_t n = sizeof programs / sizeof *programs;
    List examples = listdir("examples");
    Re *runs = own("^journey\\s+\\w+", 1);
    for (size_t j=0; j<examples.n; j++) {
        const char *name = examples.v[j];
        char *path = at_path("examples",name);
        if (starts(name,"refused") || !is_program(path)) continue;
        char *src = program_text(path);
        if (!src) die("cannot read %s",path);
        if (!matches(runs,src)) continue;
        size_t i=0;
        while (i<n && strcmp(name,programs[i]) && strcmp(name,say("%s.glean",programs[i]))) i++;
        if (i==n) die("%s needs a hosted entry",path);
    }
    for (size_t i = 0; i < n; i++) {
        const char *name = programs[i];
        char *path = say("examples/%s%s",name,strcmp(name,"bridge") ? ".glean" : "");
        Ran r = run(ARGV(argv[1],"--said",path),(How){0});
        if (r.code || !r.out_n || strlen(r.out) != r.out_n) die("%s: %s",path,r.err);
        const char *why = NULL;
        const J *doc = json(r.out,&why), *journeys = doc ? at(doc,"journeys") : NULL;
        if (!is(journeys,J_ARR) || !journeys->len) die("%s: missing checked journeys",path);
        char *sha = sha_of(r.out,r.out_n);
        addf(&manifest,"%s %s\n",sha,path);
        printf("static const char frame%zu[] = GLEAN_PACKAGE_MAGIC\n",i);
        for (size_t j = 0; j < r.out_n; j++) {
            if (j % 64 == 0) putchar('"');
            printf("\\%03o",(unsigned char)r.out[j]);
            if (j % 64 == 63 || j + 1 == r.out_n) puts("\"");
        }
        puts(";");
        addf(&table,"{\"%s\", frame%zu, sizeof frame%zu, \"%s\", %zu},\n",name,i,i,sha,journeys->len);
    }
    spit_text(at_path(argv[2],"host-sources.txt"),manifest.s);
    printf("static const char source_id[] = \"%s\";\nstatic const Program programs[] = {\n%s};\n",
           sha_of(manifest.s,manifest.n),table.s);
    return fflush(stdout) || ferror(stdout);
}
