struct node { int val; struct node *next; };
void f(struct node *p, struct node *q) { p->next = q; }
