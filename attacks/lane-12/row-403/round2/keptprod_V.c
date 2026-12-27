#include <stdlib.h>
struct box { int *p; int v; };
int *mk(void);
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *m = mk(); int *z = a[0]; a[0] = m; int d = a[k] == q; a[0] = z; free(m); return d; }
