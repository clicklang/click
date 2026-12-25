struct node { int v; struct node *next; }; int get(struct node *h) { return h->v; } int f(void) { struct node n; int r; r = get(&n); return r; }
