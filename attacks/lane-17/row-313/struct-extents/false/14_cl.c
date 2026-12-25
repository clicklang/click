struct h { int cap; int len; };
void g(int *q) { *q = 0; } void f(struct h *n, int *d, int *slot, int *q) { n->len = 2; g(q); }
