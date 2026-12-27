#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { unsigned long u = (unsigned long)b->p; renew(b); return b->p == (int *)u; }
