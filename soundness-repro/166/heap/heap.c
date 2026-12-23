#include <stdlib.h>
int same(int *p, int *q) { return 0; }
int put(int *q) { *q = 5; return 0; }
int f(int *old) {
    int *q = malloc(4);
    if (q == 0) { return 0; }
    *q = 2;
    int r = 0;
    if (old == q) { same(old, q); put(q); same(old, q); r = *q; }
    free(q);
    return r;
}
