struct node { int val; struct node *next; };
struct node *push(struct node *p, struct node *q, int x, int *y) { q->val = x; q->next = p; return q; }
