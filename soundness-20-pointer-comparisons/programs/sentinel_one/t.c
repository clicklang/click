struct node { struct node *next; int v; };
int f(struct node *h, struct node *s) { return h->next == s; }
