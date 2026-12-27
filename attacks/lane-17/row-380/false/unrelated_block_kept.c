struct node { struct node *next; int v; };
void drop1(struct node *p, int *r);
int f(struct node *p, struct node *q, int *r) { drop1(p, r); return q == 0; }