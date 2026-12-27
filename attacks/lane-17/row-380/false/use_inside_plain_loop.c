struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q, int n) { int c = 0; drop(p); while (n > 0) { c = q == 0; n = n - 1; } return 0; }