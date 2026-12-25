struct node { int value; struct node *next; };
void f(struct node *n, int *q) { *q = 1; n->value = 2; *q = 3; }
