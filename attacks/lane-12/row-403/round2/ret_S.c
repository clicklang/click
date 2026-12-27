#include <stdlib.h>
struct box { int *p; int v; };
struct box *nb(void);
void db(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { struct box *w = nb(); int d = w->p == q; db(w); return d; }
