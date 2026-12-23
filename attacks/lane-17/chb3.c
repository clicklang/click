struct node { struct node *next; };
int f(struct node *p, struct node *q, int *slot) { p->next = q; return 1; }
