struct node { struct node *next; int v; };
void drop1(struct node *p, struct node *r);
int f(struct node *p, struct node *q, struct node *r) { drop1(p, r); return q == 0; }