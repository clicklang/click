struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *r) { drop(p); return r == 0; }