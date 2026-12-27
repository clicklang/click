#include <stdlib.h>
struct box { int *p; };
void renew(struct box *b) { int *n = malloc(4); if (n == 0) { return; } *n = 7; int *o = b->p; b->p = n; free(o); }
int f(struct box *b) { int *o = b->p; renew(b); return b->p == o; }
