#include <stdlib.h>
struct box { int *p; int v; };
void leak(struct box *b) { int *n = malloc(4); if (n == 0) { b->p = 0; } else { b->p = n; } }
int f(struct box *b, struct box *c, int **a, int *q, int k) { leak(b); return b->p == q; }
