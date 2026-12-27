#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b); void renew_open(struct box *b); void renew_outer(struct box *b); void leak(struct box *b);
void wrap(struct box *b); void hide(struct box *b); void show(struct box *b); void move(struct box *b, struct box *c);
int *peek(struct box *b); int *peekeq(struct box *b); void fill(struct box *b); void other(int *x);
int f(struct box *b, struct box *c, int **g, int *q, int *s, int k) { int v = 0; int i = 0; int d = 0; while (i < 3) { d = b->p == q; renew(b); i = i + 1; } return d; }
