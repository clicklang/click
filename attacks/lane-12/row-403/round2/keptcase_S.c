#include <stdlib.h>
struct box { int *p; int v; };
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *m = malloc(4); if (m == 0) { return 0; } int *z = a[0]; a[0] = m; int d = 0; if (k == 0) { d = a[k] == q; } a[0] = z; free(m); return d; }
