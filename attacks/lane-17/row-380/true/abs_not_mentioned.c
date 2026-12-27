struct node { struct node *next; int v; };
void put(struct node *p);
int f(struct node *p, struct node *q) { put(p); return p == q; }