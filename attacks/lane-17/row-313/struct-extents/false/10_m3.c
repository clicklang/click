struct h { int cap; int len; };
struct node { int val; struct node *next; };
void f(struct h *n, int *d, int *y) { n->len = 2; }
