struct node { struct node *next; int v; };
int f(struct node *a) { return a->next == a; }
