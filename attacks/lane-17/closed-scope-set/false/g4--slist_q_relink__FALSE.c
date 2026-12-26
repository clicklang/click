struct node { int value; struct node *next; };
void f(struct node *n, int *q, int *z, struct node *m) {
    *q = 1; n->next = m;
}
