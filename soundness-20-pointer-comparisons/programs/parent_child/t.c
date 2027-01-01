struct t { struct t *l; struct t *r; struct t *up; };
int f(struct t *n) { struct t *p = n->up; if (p == 0) return 0; return p->l == n; }
