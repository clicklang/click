struct list_head { struct list_head *next; struct list_head *prev; };
int f(struct list_head *n, struct list_head *p, struct list_head *x) { if (n == p || n == x) return 0; n->next = x; n->prev = p; return 1; }
