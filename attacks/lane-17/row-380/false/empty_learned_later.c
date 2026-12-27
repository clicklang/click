struct node { struct node *next; int v; };
struct node *clear(struct node *p);
void drop(struct node *p);
int f(struct node *p, struct node *q) { struct node *k; k = clear(p); if (k == 0) { return q == 0; } drop(k); return 0; }