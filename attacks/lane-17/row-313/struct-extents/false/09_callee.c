struct h { int cap; int len; };
void h(struct h *n) { n->len = 2; }
void f(struct h *n, int *d, int *slot) { h(n); }
