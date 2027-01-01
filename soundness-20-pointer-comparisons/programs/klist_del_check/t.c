struct list_head { struct list_head *next; struct list_head *prev; };
int f(struct list_head *e) { struct list_head *p = e->prev; struct list_head *n = e->next; if (p->next != e) return 0; if (n->prev != e) return 0; return 1; }
