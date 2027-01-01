struct n { struct n *next; int v; };
int eq(struct n *p, struct n *q) { return p == q; }
int f(struct n *a) { return eq(a->next, a); }
