struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p) { void *q = p; drop(p); return q == 0; }