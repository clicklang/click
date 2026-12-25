struct node { int value; struct node *next; };
struct node *push(struct node *head, struct node *n, int v) { n->value = v; n->next = head; return n; }
