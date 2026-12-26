struct node { int value; struct node *next; };
void f(struct node *n, int *q, int *z) {
    n->value = 3;
    *q = 1;
}
