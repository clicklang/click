struct node { struct node *next; int v; };
void drop(struct node *p);
struct node *del(struct node *p, int k);
int f(struct node *p, struct node *q) { struct node *r = del(p, 3); int c = q == 0; drop(r); return c; }