struct h { int *p; };
struct h mk(int *p) { struct h h; h.p = p; return h; }
int f(void) { int x = 1; struct h h = mk(&x); *h.p = 2; return x; }
