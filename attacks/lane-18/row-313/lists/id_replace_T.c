struct node { int val; struct node *next; };
void f(struct node *p, struct node *a, struct node *q) { p->next = q; }
