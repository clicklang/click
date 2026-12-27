#include <stdlib.h>
struct box { int *p; int v; };
int *mk(void);
void dr(int *n);
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *z = 0; int n = 0; while (n < 2) { int *m = mk(); z = m; dr(m); n = n + 1; } return z == q; }
