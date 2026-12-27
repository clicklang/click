#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
void wr(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { renew(b); wr(b); int d = b->p == q; return d; }
