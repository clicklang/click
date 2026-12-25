struct node { int val; struct node *next; };
void g(struct node *p, struct node *q) { p->next = q; } void f(struct node *p, struct node *q) { g(p, q); }
