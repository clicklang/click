struct t { struct t *l; struct t *r; struct t *up; int k; };
struct root { struct t *n; };
int f(struct root *r, struct t *x) { return r->n == x; }
