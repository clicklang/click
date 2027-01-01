struct node { struct node *next; int v; };
int f(struct node *h) { return h->next == h; }
