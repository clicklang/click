struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q) { if (q == p) { drop(p); return q == 0; } drop(p); return 0; }