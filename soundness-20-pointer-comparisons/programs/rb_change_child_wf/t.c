struct t { struct t *l; struct t *r; struct t *up; int k; };
void f(struct t *o, struct t *w, struct t *p) { if (p->l == o) p->l = w; else p->r = w; }
