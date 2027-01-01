struct node { struct node *next; int v; };
static struct node nil;
int f(struct node *x) { return x->next == &nil; }
