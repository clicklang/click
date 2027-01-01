struct list_head { struct list_head *next; struct list_head *prev; };
int f(struct list_head *e, struct list_head *h) { return e->prev == h; }
