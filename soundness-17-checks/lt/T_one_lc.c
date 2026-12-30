#include <stdlib.h>
struct N { int v; struct N *next; struct N *left; struct N *right; };
struct B { int *data; int cap; struct N *head; struct N *tail; };
void log_it(void); void visit(struct N *h); void fill(int *p); void count(int *k); struct N *node(void); struct N *push(struct N *h); int *more(int *old);
int f(struct B *b, int *k, int c) { struct N *n; struct N *h2; int *p; int *q; int i; int z; n = node(); h2 = node(); n->next = h2; b->head = n; b->tail = h2; i = 0; while (i < 3) { count(k); i = i + 1; } z = b->head == b->tail; free(h2); free(n); return z; }
