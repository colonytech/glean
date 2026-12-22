// The same process provides both the compiler ABI and the softspace session.
#include <stdio.h>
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
    if (argc > 1 && (!strcmp(argv[1], "--session") || !strcmp(argv[1], "--batch")))
        return glean_main(argc, argv);
    if (argc > 1 && !strcmp(argv[1], "--glean-version")) {
        puts("glean 0.1.0 / Lean 4.35.0");
        return 0;
    }
    if (argc > 1 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
        puts("glean 0.1.0\n  --batch FILE...    check independent modules in one process"
             "\n  --session FILE     check and revisit revisions over JSON lines\n");
        fflush(stdout);
    }
    return lean_main(argc, argv);
}
