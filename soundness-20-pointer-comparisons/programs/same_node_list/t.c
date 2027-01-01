struct node { struct node *next; int v; };
int f(struct node *a, struct node *b) { return a == b; }
