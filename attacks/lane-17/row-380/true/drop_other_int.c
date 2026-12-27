struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, int *r) { drop(p); return r == 0; }