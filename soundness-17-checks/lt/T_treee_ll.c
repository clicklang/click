#include <stdlib.h>
struct N { int v; struct N *next; struct N *left; struct N *right; };
struct B { int *data; int cap; struct N *head; struct N *tail; };
void log_it(void); void visit(struct N *h); void fill(int *p); void count(int *k); struct N *node(void); struct N *push(struct N *h); int *more(int *old);
struct N *f(struct N *l, struct N *r, int *k, int c) { struct N *n; struct N *h2; int *p; int *q; int i; int z; n = node(); n->left = 0; n->right = 0; i = 0; while (i < 3) { log_it(); i = i + 1; } z = n->left == n->right; n->left = l; n->right = r; return n; }
