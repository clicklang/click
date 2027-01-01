struct t { struct t *l; struct t *r; struct t *up; int k; };
struct root { struct t *n; };
void f(struct t *o, struct t *w, struct t *p, struct root *r) { if (p) { if (p->l == o) p->l = w; else p->r = w; } else r->n = w; }
