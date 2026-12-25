// The same process provides both the compiler ABI and the softspace session.
#define _POSIX_C_SOURCE 200809L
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
                     !strcmp(argv[1], "--compile-batch") || !strcmp(argv[1], "--compile-dag") ||
                     !strcmp(argv[1], "--law-batch")))
        return glean_main(argc, argv);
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
        puts("glean 0.8.1 / Lean 4.35.0");
        return 0;
    }
    if (argc > 1 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
        puts("glean 0.8.1\n  --law [--opt] [--cuda-occ] [--seal-out S] FILE  check a law and print it as c, out and back"
             "\n  --seal FILE                      check a law and say what its world is made of"
             "\n  --law-batch DIR [--seal] FILE... check and print a folder of laws sharing one header"
             "\n  --batch [-j N] [-D...] FILE...   check independent modules in input order"
             "\n  --compile-batch DIR [-j N] [-D...] FILE...  compile independent modules into a new directory"
             "\n  --compile-dag DIR [-j N] [-D...] FILE...    compile a module dependency dag in wavefronts"
             "\n  --session FILE                   check and revisit revisions over JSON lines\n");
        fflush(stdout);
    }
    return lean_main(argc, argv);
}
