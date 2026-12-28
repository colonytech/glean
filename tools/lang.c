// lang: what tells other tools how glean reads is sound. the textmate grammar is json, and every pattern in it is one that can be read.
// the linguist stanza names the scope and the extension, and its samples are glean and nothing else: a world and a law, with no line of another language.
#include "tool.h"

static size_t read_;
static void walk(const J *j) {
    if (is(j, J_OBJ)) for (size_t i = 0; i < j->len; i++) {
        const char *k = j->key[i];
        if ((!strcmp(k, "match") || !strcmp(k, "begin") || !strcmp(k, "end")) && str(j->v[i])) {
            const char *why; if (!pattern(j->v[i]->s, 1, &why)) die("lang: the pattern %s is not read: %s", j->v[i]->s, why);
            read_++;
        }
        walk(j->v[i]);
    } else if (is(j, J_ARR)) for (size_t i = 0; i < j->len; i++) walk(j->v[i]);
}
int main(void) {
    char *text = slurp("lang/syntaxes/glean.tmlanguage.json", NULL); const char *why = "it is not there";
    const J *tm = text ? json(text, &why) : NULL; if (!tm) die("lang: lang/syntaxes/glean.tmlanguage.json: %s", why);
    const J *types = at(tm, "fileTypes"); int named = 0;
    for (size_t i = 0; is(types, J_ARR) && i < types->len; i++) named |= str(types->v[i]) && !strcmp(types->v[i]->s, "glean");
    if (!str(at(tm, "name")) || strcmp(at(tm, "name")->s, "glean") || !str(at(tm, "scopeName")) || strcmp(at(tm, "scopeName")->s, "source.glean") || !named) die("lang: the grammar is not named glean, source.glean, for .glean files");
    walk(tm);
    printf("textmate grammar: valid json, and all %zu of its patterns are read\n", read_);
    char *yml = slurp("lang/linguist/languages.yml", NULL);
    if (!yml || !starts(yml, "glean:\n") || !strstr(yml, "type: programming") || !strstr(yml, "tm_scope: source.glean") || !strstr(yml, "\".glean\"")) die("lang: the linguist stanza does not name glean, a programming language of .glean files");
    Re *world = own("^world\\s+\\w+\\s+(?:closed|nested)\\s+where\\b", 1), *law = own("^law\\s+\\w+", 1), *other = own("^(?:import|open|def|theorem|example|namespace|end|#\\w+)\\b", 1);
    List all = listdir("lang/linguist/samples/glean"); size_t samples = 0;
    for (size_t i = 0; i < all.n; i++) if (ends(all.v[i], ".glean")) {
        char *s = slurp(say("lang/linguist/samples/glean/%s", all.v[i]), NULL);
        if (!s || !matches(world, s) || !matches(law, s)) die("lang: the sample %s has no closed world with a law", all.v[i]);
        if (matches(other, s)) die("lang: the sample %s has a line that is not glean", all.v[i]);
        samples++;
    }
    if (samples < 3) die("lang: linguist asks for samples, and there are %zu", samples);
    printf("linguist stanza and %zu samples: glean and nothing else\n", samples);
    printf("lang: the registration files are sound\n");
    return 0;
}
