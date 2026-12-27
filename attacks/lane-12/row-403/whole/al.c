#include <stdlib.h>
struct box { int *p; };
void put(struct box *b, struct box *c) { int *n = malloc(4); if (n == 0) { return; } *n = 1; free(c->p); c->p = n; b->p = n; }
int g(struct box *b, struct box *c, int *q) { put(b, c); return b->p == q; }
