#include <stdlib.h>
struct box { int *p; int v; };
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *m = malloc(4); if (m == 0) { return 0; } int *z = b->p; b->p = m; int d = c->p == q; b->p = z; free(m); return d; }
