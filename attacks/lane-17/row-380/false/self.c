struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p) { drop(p); return p == 0; }