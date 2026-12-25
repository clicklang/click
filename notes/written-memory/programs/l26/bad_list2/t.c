struct node { int v; struct node *next; }; int h(struct node *p) { return p->v; } int f(struct node *a, struct node *b, struct node *q) { a->next = q; b->next = a; b->v = 1; return h(b); }
