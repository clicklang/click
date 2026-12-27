#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *m = malloc(4); if (m == 0) { return 0; } int *z = a[0]; a[0] = m; renew(b); int d = a[k] == q; a[0] = z; free(m); return d; }
