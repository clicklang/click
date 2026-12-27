struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q, int c) { if (c) { drop(p); } else { drop(p); } return q == 0; }