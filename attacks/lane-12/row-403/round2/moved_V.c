#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
void mv(struct box *b, struct box *c);
int f(struct box *b, struct box *c, int **a, int *q, int k) { renew(b); mv(b, c); return c->p == q; }
