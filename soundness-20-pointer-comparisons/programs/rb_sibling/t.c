struct t { struct t *l; struct t *r; struct t *up; int k; };
struct t *f(struct t *n) { struct t *p = n->up; if (p->l == n) return p->r; return p->l; }
