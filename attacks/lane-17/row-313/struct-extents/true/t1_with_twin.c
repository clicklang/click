struct node { int value; struct node *next; };
void f(struct node *n, int *q) { *q = 1; *q = 2; }
