struct node { struct node *next; int v; };
struct node *split(struct node *p);
void take(struct node *p);
int f(struct node *p, struct node *q) { struct node *r = split(p); int c = p == q; take(r); return c; }