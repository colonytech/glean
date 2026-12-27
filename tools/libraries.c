// Run the installed laws through the two paths of the same machine. Compare
// every answer, including the machine's counts and the return of each journey.
#include "tool.h"

static void both(char *glean, char *name, size_t journeys) {
    How how = {.seconds=600, .bare=1};
    Ran a = run(ARGV(glean, "--run", name, "--walked"),how);
    Ran b = run(ARGV(glean, "--run", name, "--coded"),how);
    if (a.code || b.code) die("%s: %s%s%s%s",name,a.err,a.out,b.err,b.out);
    List walk = lines(strip(a.out)), code = lines(strip(b.out));
    if (walk.n != journeys+1 || code.n != journeys+2 ||
        !starts(code.v[journeys],"the laws: ") ||
        !starts(walk.v[journeys],"the machine: ") ||
        strcmp(walk.v[journeys],code.v[journeys+1]))
        die("%s: machine accounts differ\n%s%s",name,a.out,b.out);
    for (size_t i=0; i<journeys; i++)
        if (!ends(walk.v[i],", returned") || strcmp(walk.v[i],code.v[i]))
            die("%s: %s / %s",name,walk.v[i],code.v[i]);
    printf("%s: %zu returned, walked and coded\n",name,journeys);
}

int main(int argc, char **argv) {
    if (argc != 2) die("usage: libraries glean");
    char *glean = real(argv[1]);
    both(glean,"@up",48);
    both(glean,"@air",1);
    both(glean,"@water",4);
    both(glean,"@qbit",3);
    both(glean,"@pbit",2);
    both(glean,"law/library/joined.glean",1);
    return 0;
}
