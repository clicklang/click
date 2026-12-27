#include <stdlib.h>
struct box { int *p; int v; };
typedef void (*cb)(struct box *);
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { cb h = renew; h(b); return b->p == q; }
