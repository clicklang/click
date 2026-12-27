#include <stdlib.h>
struct box { int *p; int v; };
void ro(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { ro(b); int d = b->p == q; return d; }
