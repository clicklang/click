#include <stdlib.h>
struct o { int *p; int *r; int *t; int k; };
struct nd { struct nd *up; struct nd *next; int v; };
void del(struct o *b);
void use(int *z);
void idle(struct o *b);
int *id(int *z);
int f(struct o *b, struct o *e, int *w, int *y) { int *x = b->r; e->k = 1; w[0] = 4; del(b); unsigned long c = (unsigned long)x; return 0; }
