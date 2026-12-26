#include <stdlib.h>
void ec(int *x) { free(x); }
int f(int *r, int *s) {
    ec(r);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = s;
    if (s == q) t = q;
    *q = 1;
    if (s == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
