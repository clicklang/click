struct n { int value; struct n *next; };
void f(struct n *n, int *q) { n->value = 2; }
