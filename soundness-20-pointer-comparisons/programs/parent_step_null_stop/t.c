struct t { struct t *l; struct t *r; struct t *up; int k; };
int f(struct t *n, struct t *stop) { struct t *p = n->up; return p == stop; }
