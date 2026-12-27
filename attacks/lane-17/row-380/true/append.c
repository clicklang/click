struct node { struct node *next; int v; };
struct node *app(struct node *p, struct node *r);
void drop(struct node *p);
int f(struct node *p, struct node *r) { struct node *s = app(p, r); int c = p == r; drop(s); return c; }