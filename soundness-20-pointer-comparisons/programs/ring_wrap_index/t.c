struct ring { int *base; int cur; int n; };
void f(struct ring *r) { int *c = r->base + r->cur + 1; if (c == r->base + r->n) r->cur = 0; else r->cur = r->cur + 1; }
