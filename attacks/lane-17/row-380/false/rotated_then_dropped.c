struct node { struct node *next; int v; };
void drop(struct node *p);
struct node *rot(struct node *p);
int f(struct node *p, struct node *q) { struct node *r = rot(p); drop(r); return q == 0; }