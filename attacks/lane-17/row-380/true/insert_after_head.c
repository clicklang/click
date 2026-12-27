struct node { struct node *next; int v; };
void drop(struct node *p);
struct node *ins(struct node *p, int k);
int f(struct node *p, struct node *q) { struct node *r = ins(p, 4); int c = r == q; drop(r); return c; }