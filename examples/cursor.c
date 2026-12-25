#include <stdio.h>
#include <string.h>
#include "cursor.inc"

int main(void) {
    cursor w = {{29}, {4, 67}}, first = w;
    cross(&w);
    int ok = sizeof w == 24 && w.root[0] == (29 ^ 67) && w.child[0] == 67 && w.child[1] == 4;
    cross_back(&w);
    ok &= !memcmp(&w, &first, sizeof w);
    printf("cursor %zu bytes, root and two children %s\n", sizeof w, ok ? "returned" : "lost");
    return !ok;
}
