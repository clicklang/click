#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { int *z = q; if (k) { z = a[0]; } renew(b); return z == q; }
