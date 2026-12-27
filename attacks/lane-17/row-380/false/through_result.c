struct node { struct node *next; int v; };
void drop(struct node *p);
struct node *same(struct node *p);
int f(struct node *p) { struct node *q = same(p); drop(p); return q == 0; }