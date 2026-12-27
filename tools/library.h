// Native law modules. The locks name the local sources, including the exact
// qbit and pbit files used by the stack. Only this build reads source paths.
static const char *const libraries[] = {"up","air","water","qbit","pbit"};
#define LIBRARY_COUNT (sizeof libraries / sizeof *libraries)
static void build_library(const J *lock) {
    const J *all = at(lock, "library");
    if (!is(all, J_ARR) || all->len != LIBRARY_COUNT) die("the lock must name all five libraries");
    Buf header = {0};
    add(&header, "static const struct Library { const char *name, *text; } libraries[] = {\n");
    mkdirs(at_path(build,"glean"));
    for (size_t i = 0; i < LIBRARY_COUNT; i++) {
        const J *one = all->v[i], *files = at(one, "files");
        const char *name = libraries[i], *key = str(at(one, "name"));
        if (!key || strcmp(key, name) || !is(files,J_ARR) || !files->len)
            die("library: expected the local sources of %s",name);
        Buf source = {0};
        for (size_t j = 0; j < files->len; j++) {
            const J *item = files->v[j];
            const char *path = str(at(item,"at")), *sha = str(at(item,"sha256"));
            if (!path || !sha || path[0]=='/' || strstr(path,"..") || !ends(path,".glean") ||
                is_link(path) || !is_file(path)) die("library: expected a local %s law",name);
            size_t length;
            const char *bytes = slurp(path,&length);
            if (!bytes || !length || strlen(bytes) != length || strcmp(sha_of(bytes,length),sha))
                die("library: %s differs from the lock",path);
            // The two original vacuum laws have distinct carriers. Keep the
            // pinned source intact and give the GHZ operation its own name.
            if (!strcmp(path,"stack/qbit/laws/ghz_cavity.glean"))
                bytes = replaced(bytes,"vacuum(","ghz_vacuum(");
            add(&source,bytes);
            if (source.s[source.n-1]!='\n') add(&source,"\n");
        }
        char *unit = say("glean/lib_%s",name);
        spit_text(say("%s/%s.lean",build,unit),say("import glean.speak\ndef glean.builtin.%s : Unit := ()\n%s",name,source.s));
        reports(module(build,unit));
        addf(&header,"{\"%s\",\n\"",name);
        for (size_t k=0; k<source.n; k++) {
            if (k && !(k%64)) add(&header,"\"\n\"");
            addf(&header,"\\%03o",(unsigned char)source.s[k]);
        }
        add(&header,"\"},\n");
    }
    add(&header,"};\n");
    spit_text(at_path(build,"library.inc"),header.s);
}
