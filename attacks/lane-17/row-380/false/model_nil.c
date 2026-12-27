struct node { struct node *next; int v; };
struct node *clear(struct node *p);
int f(struct node *p, struct node *q) { struct node *k = clear(p); return q == 0; }