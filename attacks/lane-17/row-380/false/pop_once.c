struct node { struct node *next; int v; };
void drop(struct node *p);
struct node *pop(struct node *p);
int f(struct node *p, struct node *q) { p = pop(p); drop(p); return q == 0; }