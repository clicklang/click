struct node { struct node *next; int v; };
int f(struct node **h, struct node *t) { if (*h == t) { *h = t->next; return 1; } return 0; }
