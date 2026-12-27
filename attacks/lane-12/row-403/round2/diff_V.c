#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { renew(b); long t = b->p - q; return t == 0; }
