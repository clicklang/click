struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node **a, struct node *p) { drop(p); return a[1] == 0; }