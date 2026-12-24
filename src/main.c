// The same process provides both the compiler ABI and the softspace session.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern int lean_main(int, char **);
extern int glean_main(int, char **);

int main(int argc, char **argv) {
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
        puts("glean 0.6.1 / Lean 4.35.0");
        return 0;
    }
    if (argc > 1 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
        puts("glean 0.6.1\n  --law FILE         check a law and print it as c, out and back"
             "\n  --seal FILE        check a law and say what its world is made of"
             "\n  --batch FILE...    check independent modules in input order"
             "\n  --compile-batch DIR FILE...   compile independent modules into a new directory"
             "\n  --session FILE     check and revisit revisions over JSON lines\n");
        fflush(stdout);
    }
    return lean_main(argc, argv);
}
