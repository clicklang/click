struct h { int *p; };
int f(struct h *h, int *q, int *o) { h->p = q; return 0; }
