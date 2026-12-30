#include <stdlib.h>
struct N { int v; struct N *next; struct N *left; struct N *right; };
struct B { int *data; int cap; struct N *head; struct N *tail; };
void log_it(void); void visit(struct N *h); void fill(int *p); void count(int *k); struct N *node(void); struct N *push(struct N *h); int *more(int *old);
struct N *f(struct N *h, int *k, int c) { struct N *n; struct N *h2; int *p; int *q; int i; int z; n = node(); n->v = 1; n->next = 0; i = 0; while (i < 3) { log_it(); i = i + 1; } z = n->next == 0; n->next = h; return n; }
