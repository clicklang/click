struct node { struct node *next; int v; };
int find(struct node *p, int k);
int f(struct node *p, struct node *q) { int r = find(p, 3); return p == q; }