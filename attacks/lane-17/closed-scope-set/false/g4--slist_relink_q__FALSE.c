struct node { int value; struct node *next; };
void f(struct node *n, int *q, int *z, struct node *m) {
    n->next = m; *q = 1;
}
