struct t { struct t *l; struct t *r; };
void f(struct t *p, struct t *o, struct t *n) { if (p->l == o) p->l = n; else p->r = n; }
