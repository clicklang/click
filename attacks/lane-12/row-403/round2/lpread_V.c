#include <stdlib.h>
struct box { int *p; int v; };
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); } n = n + 1; } a[0] = z; return a[0] == q; }
