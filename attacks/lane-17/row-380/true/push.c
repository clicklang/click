struct node { struct node *next; int v; };
struct node *push(struct node *p, int v);
void drop(struct node *p);
int f(struct node *p, struct node *q) { struct node *r = push(p, 3); int c = p == q; drop(r); return c; }