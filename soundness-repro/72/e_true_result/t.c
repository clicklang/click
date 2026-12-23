struct h { int *p; };
void bump(struct h *h) { *(h->p) = 2; }
int caller(struct h *h, int *q) { h->p = q; *q = 1; bump(h); return *q; }
