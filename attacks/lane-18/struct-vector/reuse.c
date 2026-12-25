#include <stdlib.h>
#include <stdint.h>
int f(void) {
    int *p = malloc(4);
    if (p == 0) { return 0; }
    uintptr_t a = (uintptr_t)p;
    free(p);
    int *q = malloc(4);
    if (q == 0) { return 0; }
    uintptr_t b = (uintptr_t)q;
    int same = a == b;
    free(q);
    return same;
}
