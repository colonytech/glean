// hardening: the tools fail closed. a folder with no law, a seal that says too little, a graph with nothing to check, reports that
// disagree and a gate that runs anything but make or a program of the repository: each has to be turned away.
//
// where a check needs a glean that says the wrong thing, this program stands in for it: with GLEAN_STUB set it answers as that glean would.
#include "tool.h"

static char *self, *tmp;
static int checks;

static void check(int ok, const char *what, Ran r) {
    checks++;
    if (!ok) die("hardening: %s\n%s%s", what, r.out, r.err);
}
static Ran with(const char *stub, char *const argv[]) {
    const char *env[] = {stub ? say("GLEAN=%s", self) : "GLEAN_KEEP=1", stub ? say("GLEAN_STUB=%s", stub) : "GLEAN_STUB", NULL};
    return run(argv, (How){.env = env});
}
static char *file(const char *name, const char *text) { char *p = at_path(tmp, name); spit_text(p, text); return p; }
static char *graph(const char *name, const char *nodes) {
    return file(name, say("{\"schema\": \"glean.graph.v1\", \"name\": \"test\", \"theorems\": {\"t1\": \"desc\"}, \"nodes\": %s}", nodes));
}
static char *node(const char *gate) {
    return say("[{\"id\": \"n1\", \"of\": \"unit\", \"does\": \"checks a file\", \"by\": [\"t1\"], \"erases\": \"0 bits\", \"gate\": %s}]", gate);
}

static int stub(const char *mode, int argc, char **argv) {
    int law = 0, seal = 0;
    for (int i = 1; i < argc; i++) { law |= !strcmp(argv[i], "--law"); seal |= !strcmp(argv[i], "--seal"); }
    if (!strcmp(mode, "bad_seal")) { if (law) { puts("/* generated */"); return 0; } if (seal) { puts("{\"world\": \"mini\"}"); return 0; } return 1; }
    if (!strcmp(mode, "conflict")) { puts("'foo.thm' depends on axioms: [sorryAx]"); puts("'foo.thm' does not depend on any axioms"); return 0; }
    if (!strcmp(mode, "inc_seal")) { puts("{\"world\": \"w\", \"closed\": true}"); return 0; }
    return 1;
}

int main(int argc, char **argv) {
    if (getenv("GLEAN_STUB")) return stub(getenv("GLEAN_STUB"), argc, argv);
    self = real(argv[0]); mkdirs(".build"); tmp = tempdir(".build");
    char *glean = real(".build/toolchain/bin/glean");
    Ran r;

    // the header the tools stand on
    check(!strcmp(sha_of("abc", 3), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"), "sha-256 of abc", (Ran){0, "", 0, "", 0});
    check(!strcmp(sha_of("", 0), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "sha-256 of nothing", (Ran){0, "", 0, "", 0});
    const char *why; const J *j = json("{\"a\": [1, 2.5, true, null], \"b\": \"x\\u00e9\\n\"}", &why); Buf b = {0};
    if (j) json_out(&b, j);
    check(j && !strcmp(b.s, "{\"a\": [1, 2.5, true, null], \"b\": \"x\\u00e9\\n\"}"), "json read and written back", (Ran){0, "", 0, "", 0});
    check(!json("{\"a\": 1,}", &why) && !json("[1 2]", &why) && !json("\"open", &why) && !json("[1] x", &why), "json that is not json is turned away", (Ran){0, "", 0, "", 0});
    check(matches(own("^[0-9]+ passes and 0 failures$", 0), "77 passes and 0 failures") && !matches(own("^[0-9]+ passes and 0 failures$", 0), "77 passes and 1 failures")
          && matches(own("(a*)*b", 0), "aab") && matches(own("x{2,3}y|z\\b", 0), "wxxy") && !pattern("(?=a)", 0, &why) && !pattern("\\1", 0, &why) && !pattern("(a", 0, &why),
          "patterns", (Ran){0, "", 0, "", 0});

    // law
    char *empty = at_path(tmp, "empty"); mkdirs(empty);
    r = with(NULL, ARGV(glean, "--laws", empty)); check(r.code != 0, "an empty folder should fail", r);
    r = with(NULL, ARGV(glean, "--laws", "examples", "nonexistent_law_xyz")); check(r.code != 0, "a name that chooses no law should fail", r);
    mkdirs(at_path(tmp, "refused_empty")); file("refused_empty/refused_empty.glean", "-- a file that expects nothing\n");
    r = with("exit1", ARGV(glean, "--laws", at_path(tmp, "refused_empty"))); check(r.code != 0, "a refused file that expects nothing should fail", r);
    mkdirs(at_path(tmp, "bad_seal")); file("bad_seal/mini.glean", "world mini closed where\n  registers\n    a[k < 1] : u64\n");
    r = with("bad_seal", ARGV(glean, "--laws", at_path(tmp, "bad_seal"))); check(r.code != 0 && strstr(r.out, "incomplete seal"), "a seal that says too little should fail", r);

    // the machine
    const char *w4 = "world w closed where\n  registers\n    a[k < 4] : u32\n";
    r = with(NULL, ARGV(glean, "--run", file("good.glean", say("%slaw up() of w { a[0] += 1 }\njourney j { round { up() back up() } }\n", w4))));
    check(r.code == 0 && strstr(r.out, "j: 2 instructions") && strstr(r.out, ", returned"), "a journey that comes back should return", r);
    r = with(NULL, ARGV(glean, "--run", file("lost.glean", say("%slaw up() of w { a[0] += 1 }\njourney j { round { up() } }\n", w4))));
    check(r.code != 0 && strstr(r.out, "LOST") && strstr(r.err, "a round did not come back"), "a round that does not come back should be lost", r);
    r = with(NULL, ARGV(glean, "--run", file("past.glean", say("%slaw puts(i) of w { a[i] += 1 }\njourney j { puts(4) }\n", w4))));
    check(r.code != 0 && strstr(r.err, "is past the 4 that are laid"), "a place past what is laid should stop the machine", r);
    r = with(NULL, ARGV(glean, "--run", file("nothing.glean", say("%slaw over(n) of w { a[0] += 7 / n }\njourney j { over(0) }\n", w4))));
    check(r.code != 0 && strstr(r.err, "is divided by nothing"), "a number divided by nothing should stop the machine", r);
    const char *asks = "world w closed where\n  registers\n    a[k < 1] : i64\n    off[k < 1] : i64\n  fns\n    down(n) = n < 1 ? 0 : 1 + down(n - 1)\n    twice(x) = x + x\n    stepped(n) = n < 1 ? 0 : twice(n + 1) + stepped(n - 1) + n\n";
    r = with(NULL, ARGV(glean, "--run", file("frame.glean", say("%slaw lays(n) of w { a[0] += stepped(n) }\nlaw holds(v) of w { off[0] ^= a[0] ^ v }\njourney j { lays(3) round { holds(24) } }\n", asks))));
    check(r.code == 0 && strstr(r.out, "j: 2 instructions") && strstr(r.out, ", returned"), "a fn that asks itself should keep what it was given while a fn it asks is given its own", r);
    r = with(NULL, ARGV(glean, "--run", at_path(tmp, "frame.glean"), "--walked"));
    check(r.code == 0 && strstr(r.out, "j: 2 instructions") && strstr(r.out, ", returned"), "a fn that asks itself should keep what it was given where the law is walked", r);
    r = with(NULL, ARGV(glean, "--run", file("deep.glean", say("%slaw lays(n) of w { a[0] += down(n) }\njourney j { lays(1048576) }\n", asks))));
    check(r.code != 0 && strstr(r.err, "a fn asks itself 1048576 deep and no deeper"), "a fn that asks itself deeper than 2^20 should stop the machine", r);
    // two truths met by & or by | are 1 and 0, and the printed c meets them as numbers: a compiler that would ask whether && was meant is told
    r = with(NULL, ARGV(glean, "--law", file("truths.glean", "world w closed where\n  registers\n    a[k < 1] : i64\n    b[k < 2] : i64\n"
        "law meets() of w { a[0] += ((b[0] == 1) & (b[1] != 2)) + ((b[0] < 1) | (b[1] > 2)) + ((b[0] == 1) & b[1]) }\n")));
    check(r.code == 0 && strstr(r.out, "((int32_t)(w->b[0] == 1) & (int32_t)(w->b[1] != 2))") && strstr(r.out, "((int32_t)(w->b[0] < 1) | (int32_t)(w->b[1] > 2))")
          && strstr(r.out, "((w->b[0] == 1) & w->b[1])"), "two truths met by & or | should be met as numbers in the printed c", r);
    r = with(NULL, ARGV(glean, "--run", at_path(tmp, "good.glean"), "--walked", "--coded"));
    check(r.code != 0 && strstr(r.err, "are two ways of doing a law"), "a run asked for both walked and as code should be refused", r);
    r = with(NULL, ARGV(glean, "--run", file("none.glean", say("%slaw up() of w { a[0] += 1 }\n", w4))));
    check(r.code != 0 && strstr(r.err, "there is no journey in it"), "a program with no journey should not run", r);
    r = with(NULL, ARGV(glean, "--run", file("gap.glean", "world w closed where\n  registers\n    a[k < 1] : u8\n    b[k < 1] : u64\nlaw up() of w { a[0] += 1 }\njourney j { up() }\n")));
    check(r.code != 0 && strstr(r.out, "there is a gap before b"), "a world with a byte that is no register's should not be run", r);
    r = with(NULL, ARGV(glean, at_path(tmp, "gap.glean")));
    check(r.code != 0 && strstr(r.out, "there is a gap before b"), "a world with a byte that is no register's should be refused where it is declared", r);

    // graph
    char *ok = graph("ok.json", node("{\"absent\": [\"nonexistent_file.xyz\"]}"));
    r = with(NULL, ARGV(glean, "--graph", ok)); check(r.code == 0 && strstr(r.out, "1 of 1 pass"), "a graph with one gate that holds should pass", r);
    r = with(NULL, ARGV(glean, "--graph", ok, "--only", "does_not_exist")); check(r.code == 2 && strstr(r.out, "unknown graph node"), "an unknown node in --only should fail", r);
    r = with(NULL, ARGV(glean, "--graph", ok, "--only", "")); check(r.code == 2, "an empty --only should fail", r);
    r = with(NULL, ARGV(glean, "--graph", graph("empty_nodes.json", "[]"), "--refuses")); check(r.code == 0, "a graph with no nodes should be refused", r);
    r = with(NULL, ARGV(glean, "--graph", graph("empty_gate.json", node("[]")), "--refuses")); check(r.code == 0, "an empty list of gates should be refused", r);
    r = with(NULL, ARGV(glean, "--graph", graph("empty_thm.json", node("{\"theorem\": \"dummy.lean\", \"names\": []}")), "--refuses")); check(r.code == 0, "a theorem gate with no names should be refused", r);
    r = with(NULL, ARGV(glean, "--graph", graph("empty_pin.json", node("{\"pinned\": {}}")), "--refuses")); check(r.code == 0, "a pinned gate with no files should be refused", r);
    file("dummy.lean", "-- stub\n");
    r = with("conflict", ARGV(glean, "--graph", graph("conflict.json", node("{\"theorem\": \"dummy.lean\", \"names\": [\"foo.thm\"]}"))));
    check(r.code != 0 && strstr(r.out, "conflicting"), "axiom reports that disagree should fail", r);
    file("w.lean", "-- stub\n");
    r = with("inc_seal", ARGV(glean, "--graph", graph("inc_seal.json", node("{\"seal\": \"w.lean\"}")))); check(r.code != 0 && strstr(r.out, "incomplete seal"), "a seal that says too little should fail in a graph", r);
    r = with(NULL, ARGV(glean, "--graph", graph("typed.json", node("{\"run\": [\"make\", \"-e\", \"x\"], \"says\": \"x\"}")))); check(r.code == 2 && strstr(r.out, "nothing typed in its place"), "a gate that types its program should be refused", r);
    const char *outside[] = {"python3", "node", "sh", "/bin/echo", NULL};
    for (const char **p = outside; *p; p++) {
        r = with(NULL, ARGV(glean, "--graph", graph("outside.json", node(say("{\"run\": [\"%s\", \"x\"], \"says\": \"x\"}", *p)))));
        check(r.code == 2 && strstr(r.out, "is not a program of this repository"), say("a gate that runs %s should be refused", *p), r);
    }
    r = with(NULL, ARGV(glean, "--graph", graph("looks.json", node("{\"run\": [\"make\", \"x\"], \"says\": \"(?=x)\"}")))); check(r.code == 2 && strstr(r.out, "is not a pattern this reads"), "a pattern that looks around should be refused", r);

    // the stack: what is carried is what is pinned, and nothing else is carried
    {
        char *root = at_path(tmp, "stack_root"), *tool = real(".build/tools/stack"), *g = real(glean);
        mkdirs(at_path(root, "src/glean"));
        copy_file("architecture-lock.json", at_path(root, "architecture-lock.json"));
        copy_file("src/glean/step.lean", at_path(root, "src/glean/step.lean"));
        copy_file("src/machine.glean", at_path(root, "src/machine.glean"));
        copy_tree("stack", at_path(root, "stack"));
        r = with(NULL, ARGV(tool, g, root)); check(r.code == 0 && strstr(r.out, "pin each other"), "the stack as it is carried should hold", r);
        char *law = at_path(root, "stack/pbit/laws/phi_fib.glean"), *was = slurp(law, NULL);
        spit_text(law, say("%s\n", was));
        r = with(NULL, ARGV(tool, g, root)); check(r.code != 0 && strstr(r.err, "is not the"), "a carried law that moved by one byte should be refused", r);
        spit_text(law, was);
        char *lk = at_path(root, "stack/qbit/architecture-lock.json"); was = slurp(lk, NULL);
        spit_text(lk, replaced(was, "\"version\": \"", "\"version\": \"9."));
        r = with(NULL, ARGV(tool, g, root)); check(r.code != 0 && strstr(r.err, "is not the lock of qbit that is pinned"), "a carried lock that moved should be refused", r);
        spit_text(lk, was);
        spit_text(at_path(root, "stack/softpoint/laws/more.glean"), "");
        r = with(NULL, ARGV(tool, g, root)); check(r.code != 0 && strstr(r.err, "is carried and no lock names it"), "a carried file that no lock names should be refused", r);
        unlink(at_path(root, "stack/softpoint/laws/more.glean"));
        char *kernel = at_path(root, "src/glean/step.lean"); was = slurp(kernel, NULL);
        spit_text(kernel, say("%s\n", was));
        r = with(NULL, ARGV(tool, g, root)); check(r.code != 0 && strstr(r.err, "is not the kernel the lock names"), "a kernel that is not the one pinned should be refused", r);
    }
    // the ports: what stands for a device is whole, the machine has that port, and the program stands on it
    {
        char *stage = real("examples/stage.glean"), *g = real(glean);
        r = with(NULL, ARGV(g, "--run", stage, "--glow", at_path(tmp, "film"))); check(r.code != 0 && strstr(r.err, "is not a port of the machine"), "a port the machine does not have should be refused", r);
        r = with(NULL, ARGV(g, "--run", stage, "--light")); check(r.code != 0 && strstr(r.err, "is followed by the file that stands for the device"), "a port with nothing said to stand for its device should be refused", r);
        r = with(NULL, ARGV(g, "--run", stage, "--touch", file("cut.planes", "seventeen bytes.."))); check(r.code != 0 && strstr(r.err, "is not a whole number of planes"), "a glass that is not whole planes should be refused", r);
        r = with(NULL, ARGV(g, "--run", real("examples/one.glean"), "--light", at_path(tmp, "film"))); check(r.code != 0 && strstr(r.err, "nothing here is on light"), "a device for a port nothing stands on should be refused", r);
        // the whole request is read before a file is touched: a request that is refused leaves every file as it stood, and makes none
        {
            char *film = at_path(tmp, "kept.film"), *tape = at_path(tmp, "kept.tape");
            spit_text(film, "known film"); spit_text(tape, "known tape");
            #define KEPT (!strcmp(slurp(film, NULL), "known film") && !strcmp(slurp(tape, NULL), "known tape"))
            r = with(NULL, ARGV(g, "--run", stage, "played", "nosuch", "--light", film, "--sound", tape));
            check(r.code != 0 && strstr(r.err, "nosuch is not a journey that is written here") && !strstr(r.out, "instructions") && KEPT, "a journey that is not written should be refused before a file is touched", r);
            r = with(NULL, ARGV(g, "--run", stage, "played", "--walked", "--coded", "--light", film, "--sound", tape));
            check(r.code != 0 && strstr(r.err, "are two ways of doing a law") && !strstr(r.out, "instructions") && KEPT, "a run asked for both ways should be refused before a file is touched", r);
            r = with(NULL, ARGV(g, "--run", stage, "played", "--light", film, "--sound", tape, "--light", tape));
            check(r.code != 0 && strstr(r.err, "is given two files") && KEPT, "a port given two files should be refused before a file is touched", r);
            r = with(NULL, ARGV(g, "--run", stage, "played", "--light", film, "--sound", tape, "--touch", at_path(tmp, "cut.planes")));
            check(r.code != 0 && strstr(r.err, "is not a whole number of planes") && KEPT, "a glass that is not whole planes should be refused before a file is touched", r);
            unlink(film); unlink(tape);
            r = with(NULL, ARGV(g, "--run", stage, "played", "nosuch", "--light", film, "--sound", tape));
            check(r.code != 0 && !is_there(film) && !is_there(tape), "a request that is refused should make no file", r);
            // what the machine writes is opened whole or not at all. a file that can not be opened leaves the file before it as it
            // stood, one file is not given to two ports, and a file made for a request that is then refused is taken away again
            char *nowhere = at_path(tmp, "nowhere/kept.tape");
            spit_text(film, "known film"); spit_text(tape, "known tape");
            r = with(NULL, ARGV(g, "--run", stage, "played", "--walked", "--light", film, "--sound", nowhere));
            check(r.code != 0 && strstr(r.err, "can not be opened") && KEPT, "a file that can not be opened should leave the file before it as it stood, with the laws walked", r);
            r = with(NULL, ARGV(g, "--run", stage, "played", "--coded", "--light", film, "--sound", nowhere));
            check(r.code != 0 && strstr(r.err, "can not be opened") && KEPT, "a file that can not be opened should leave the file before it as it stood, with the laws as code", r);
            r = with(NULL, ARGV(g, "--run", stage, "played", "--light", film, "--sound", film));
            check(r.code != 0 && strstr(r.err, "and a device has one port") && KEPT, "one file given to two ports should be refused before it is touched", r);
            unlink(film);
            r = with(NULL, ARGV(g, "--run", stage, "played", "--light", film, "--sound", nowhere));
            check(r.code != 0 && !is_there(film), "a file made for a request that is then refused should be taken away again", r);
            // and a request that is taken empties what stood there: the film is the film of a run that began with no file
            {
                unlink(film); unlink(tape);
                r = with(NULL, ARGV(g, "--run", stage, "played", "--light", film, "--sound", tape));
                size_t fresh_n = 0, again_n = 0; char *fresh = slurp(film, &fresh_n);
                char *long_film = need(1 << 16); memset(long_film, 'x', (1 << 16) - 1); long_film[(1 << 16) - 1] = 0; spit_text(film, long_film);
                Ran again_run = with(NULL, ARGV(g, "--run", stage, "played", "--light", film, "--sound", tape));
                char *again = slurp(film, &again_n);
                check(r.code == 0 && again_run.code == 0 && fresh && again && fresh_n > 0 && again_n == fresh_n && !memcmp(fresh, again, fresh_n), "a film that stood there should be emptied before the run writes it", again_run);
            }
            // the same of the program glean prints whole in c
            char *bin = copy_of(g); if (strrchr(bin, '/')) *strrchr(bin, '/') = 0;
            char *whole = at_path(tmp, "stage.c"), *exe = at_path(tmp, "stage-whole"); const char *cc = getenv("CC") ? getenv("CC") : "cc";
            r = with(NULL, ARGV(g, "--whole", stage)); check(r.code == 0 && r.out_n, "the stage should be said whole in c", r);
            spit(whole, r.out, r.out_n);
            r = run(ARGV((char *)cc, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", say("%s/../lib/glean", bin), whole, "-o", exe, "-lm"), (How){0});
            check(r.code == 0, "the stage said whole in c should compile", r);
            spit_text(film, "known film"); spit_text(tape, "known tape");
            r = run(ARGV(exe, "--light", film, "--sound", tape, "--glow", film), (How){0});
            check(r.code != 0 && strstr(r.err, "is not a port of this program") && KEPT, "the printed c should refuse a port it does not have before a file is touched", r);
            r = run(ARGV(exe, "--light", film, "--sound", tape, "--touch", file("cut2.planes", "seventeen bytes..")), (How){0});
            check(r.code != 0 && strstr(r.err, "is not a whole number of planes") && KEPT, "the printed c should refuse a glass that is not whole planes before a file is touched", r);
            r = run(ARGV(exe, "--light", film, "--light", tape), (How){0});
            check(r.code != 0 && strstr(r.err, "is given two files") && KEPT, "the printed c should refuse a port given two files before a file is touched", r);
            unlink(film); unlink(tape);
            r = run(ARGV(exe, "--light", film, "--sound"), (How){0});
            check(r.code != 0 && !is_there(film) && !is_there(tape), "the printed c should make no file where the request is refused", r);
            spit_text(film, "known film"); spit_text(tape, "known tape");
            r = run(ARGV(exe, "--light", film, "--sound", nowhere), (How){0});
            check(r.code != 0 && strstr(r.err, "can not be opened") && KEPT, "the printed c should leave the file before it as it stood where a file can not be opened", r);
            r = run(ARGV(exe, "--light", film, "--sound", film), (How){0});
            check(r.code != 0 && strstr(r.err, "and a device has one port") && KEPT, "the printed c should refuse one file given to two ports before it is touched", r);
            unlink(film);
            r = run(ARGV(exe, "--light", film, "--sound", nowhere), (How){0});
            check(r.code != 0 && !is_there(film), "the printed c should take away a file it made for a request that is then refused", r);
            {
                unlink(film); unlink(tape);
                r = run(ARGV(exe, "--light", film, "--sound", tape), (How){0});
                size_t fresh_n = 0, again_n = 0; char *fresh = slurp(film, &fresh_n);
                char *long_film = need(1 << 16); memset(long_film, 'x', (1 << 16) - 1); long_film[(1 << 16) - 1] = 0; spit_text(film, long_film);
                Ran again_run = run(ARGV(exe, "--light", film, "--sound", tape), (How){0});
                char *again = slurp(film, &again_n);
                check(r.code == 0 && again_run.code == 0 && fresh && again && fresh_n > 0 && again_n == fresh_n && !memcmp(fresh, again, fresh_n), "the printed c should empty a film that stood there before it writes it", again_run);
            }
            #undef KEPT
        }
        // a stage whose ink is another colour is not the stage the gate works out
        char *root = at_path(tmp, "ports_root"), *tool = real(".build/tools/ports"), *was = slurp(stage, NULL);
        mkdirs(at_path(root, "examples"));
        spit_text(at_path(root, "examples/stage.glean"), was);
        r = run(ARGV(tool, g), (How){.cwd = root}); check(r.code == 0 && strstr(r.out, "each returned"), "the stage as it is written should cross its ports and return", r);
        spit_text(at_path(root, "examples/stage.glean"), replaced(was, "ink(f) = 1023 <<", "ink(f) = 1022 <<"));
        r = run(ARGV(tool, g), (How){.cwd = root}); check(r.code != 0 && strstr(r.out, "worked out here") && strstr(r.out, "FAIL") && !strstr(r.out, "each returned"), "a film that is not what the laws make of the glass should be refused", r);
        spit_text(at_path(root, "examples/stage.glean"), replaced(was, "half(y) = 24 +", "half(y) = 25 +"));
        r = run(ARGV(tool, g), (How){.cwd = root}); check(r.code != 0 && strstr(r.out, "FAIL") && !strstr(r.out, "each returned"), "a tape that is not what the laws make of the glass should be refused", r);
    }
    // a program that is a folder: a folder within it is read in its place, a name that begins with a full stop is passed over, what
    // is wrong in it is said of the file it is in, and a register of the nest is kept one way
    {
        char *root = at_path(tmp, "folder"), *g = real(glean), *in = at_path(root, "m"), *mind = at_path(in, "mind.glean");
        copy_tree("examples/bridge", root); mkdirs(in);
        if (rename(at_path(root, "mind.glean"), mind)) die("%s cannot be moved", mind);
        spit_text(at_path(root, ".left.glean"), "this is no glean\n");
        r = with(NULL, ARGV(g, "--run", root));
        check(r.code == 0 && strstr(r.out, "crossed: 3744 instructions, seen 8f1a2cf358bc376f, returned"), "a folder within a folder should be read in its place, and a name that begins with a full stop passed over", r);
        char *was = slurp(mind, NULL);
        spit_text(mind, replaced(was, "    met[0] += 1", "    met[0] += met[0]"));
        r = with(NULL, ARGV(g, root)); check(r.code != 0 && strstr(r.out, "/m/mind.glean:11:21: error: this law would lose something"), "what is wrong in a folder should be said of its file and of its line there", r);
        r = with(NULL, ARGV(g, "--json", root)); check(r.code != 0 && strstr(r.out, "/m/mind.glean\"") && strstr(r.out, "\"pos\":{\"column\":21,\"line\":11}"), "what is wrong in a folder should be said of its file as json too", r);
        spit_text(mind, was);
        char *deck = at_path(root, "deck.glean"); was = slurp(deck, NULL);
        spit_text(deck, replaced(was, "    pitch[a]              : i64 ", "    pitch[a]              : u32 "));
        r = with(NULL, ARGV(g, root)); check(r.code != 0 && strstr(r.out, "pitch is of the nest, and it is kept as u32 in deck"), "a register of the nest kept two ways should be refused", r);
    }
    // what is wrong is said once, where it stands and in the words a program is written in. the seal says a world the same way
    {
        char *g = real(glean);
        char *twice = file("once.glean", "world a nested where\n  registers\n    n[k < 1] : u64\n    x[v] : i64\nworld b nested where\n  registers\n    m[k < 1] : u64\n    x[v] : u32\n"
                                         "law la() of a { x[3] += 1  n[0] += 1 }\nlaw lb() of b { x[3] += 1  m[0] += 1 }\njourney j { la() lb() }\n");
        r = with(NULL, ARGV(g, twice));
        check(r.code != 0 && strstr(r.out, "x is of the nest, and it is kept as i64 in a") && count(r.out, "error") == 1, "a refused world should be said once, and its laws and its journeys not at all", r);
        r = with(NULL, ARGV(g, "--run", twice));
        check(r.code != 0 && count(r.out, "error") == 1 && !strstr(r.out, "instructions"), "a refused program should not be gone on, and should say nothing more", r);
        r = with(NULL, ARGV(g, file("quoted.glean", "world q closed where\n  registers\n    a[k < 2] : i32\nlaw twice() of q { a[0] += a[0] * 3 }\n")));
        check(r.code != 0 && strstr(r.out, "a[0] += a[0] * 3") && !strstr(r.out, "w->") && !strstr(r.out, "int32_t"), "a refusal should quote the statement as it is written", r);
        r = with(NULL, ARGV(g, "--seal", file("sealed.glean", "world s closed where\n  registers\n    a[k < 3] : u16\n    b[k < 1] : i16\nlaw up(n) of s { a[0] += n }\n")));
        check(r.code == 0 && strstr(r.out, "\"type\": \"u16\"") && strstr(r.out, "\"bytes\": 8,") && strstr(r.out, "\"laid\": [3]") && strstr(r.out, "\"given\": [\"n\"]") && !strstr(r.out, "_t\"") && !strstr(r.out, "sizeof"),
              "a seal should say types, sizes and what a law is given as a program writes them", r);
        r = with(NULL, ARGV(g, "--run", file("far_past.glean", "world p closed where\n  registers\n    n[k < 1] : u64\n    a[k < 1] : i64\nlaw sets() of p { n[0] -= 1 }\nlaw counts() of p { each k < n[0] { a[0] += 1 } }\njourney j { sets() counts() }\n")));
        check(r.code != 0 && strstr(r.err, "each counts as far as 2^63 - 1"), "a count past 2^63 - 1 should stop the machine, in words", r);
    }
    rmtree(tmp);
    printf("hardening: all %d fail-closed checks passed\n", checks);
    return 0;
}
