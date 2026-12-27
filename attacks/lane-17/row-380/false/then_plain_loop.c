struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q, int n) { drop(p); while (n > 0) { n = n - 1; } return q == 0; }