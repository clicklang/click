struct node { struct node *next; int v; };
void spl(struct node *p, struct node *r);
void drop(struct node *p);
int f(struct node *p, struct node *r, struct node *q) { spl(p, r); int c = r == q; return c; }