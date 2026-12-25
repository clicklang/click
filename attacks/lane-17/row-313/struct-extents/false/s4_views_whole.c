struct h { int cap; int len; };
void bump(struct h *p) { p->len = 2; }
void f(struct h *p, int *d) { bump(p); }
