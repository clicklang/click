#include <stdlib.h>
struct box { int *p; int v; };
int *pk(struct box *b);
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { renew(b); int *r = pk(b); if (r == b->p) { return r == q; } return 0; }
