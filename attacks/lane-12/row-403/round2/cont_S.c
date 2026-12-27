#include <stdlib.h>
struct box { int *p; int v; };
void both(struct box *b, struct box *c);
int f(struct box *b, struct box *c, int **a, int *q, int k) { both(b, c); return b->p == q; }
