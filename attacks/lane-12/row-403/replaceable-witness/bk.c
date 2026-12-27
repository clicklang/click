#include <stdlib.h>
struct box { int *p; };
void renew(struct box *b) {
    int *n = malloc(4);
    if (n == 0) { return; }
    *n = 7;
    int *o = b->p;
    b->p = n;
    free(o);
}
int g(struct box *b, int *q) { renew(b); return b->p == q; }
int h(struct box *b) { int *o = b->p; return g(b, o); }
