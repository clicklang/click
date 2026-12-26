#include <stdlib.h>
void ec(int *x) { free(x); }
int f(int *r, int *s) {
    ec(r);
    int *q = malloc(8);
    if (q == 0) return 7;
    int *u = q + 1;
    int *t = s;
    if (s == u) t = u;
    *u = 1;
    if (s == u) *t = 7; else *u = 7;
    int x = *u;
    free(q);
    return x;
}
