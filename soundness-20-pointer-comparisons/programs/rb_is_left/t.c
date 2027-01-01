struct t { struct t *l; struct t *r; struct t *up; int k; };
int f(struct t *n) { return n->up != 0 && n->up->l == n; }
