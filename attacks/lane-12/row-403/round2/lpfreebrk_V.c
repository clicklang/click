#include <stdlib.h>
struct box { int *p; int v; };
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *z = 0; while (k) { int *m = malloc(4); if (m == 0) { break; } z = m; free(m); break; } return z == q; }
