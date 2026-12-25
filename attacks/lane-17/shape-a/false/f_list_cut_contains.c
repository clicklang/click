struct n { int value; struct n *next; };
void f(struct n *n, struct n *t) { n->next = 0; }
