struct node { int v; struct node *next; }; int h(struct node *p) { return p->v; } int f(struct node *p, struct node *q) { p->next = q; p->v = 3; return h(p); }
