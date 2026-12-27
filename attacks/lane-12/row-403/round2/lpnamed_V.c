#include <stdlib.h>
struct box { int *p; int v; };
int *re(int *n);
int f(struct box *b, struct box *c, int **a, int *q, int k) { int i = 0; int *n = a[0]; while (i < 3) { n = re(n); i = i + 1; } a[0] = n; return a[0] == q; }
