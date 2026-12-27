struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p) { drop(p); p = 0; return p == 0; }