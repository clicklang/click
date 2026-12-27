#include <stdlib.h>
struct box { int *p; int v; };
int *o2(int *x);
void renew(struct box *b);
void r2(struct box *b) { renew(b); }
int f(struct box *b, struct box *c, int **a, int *q, int k) { r2(b); return b->p == q; }
