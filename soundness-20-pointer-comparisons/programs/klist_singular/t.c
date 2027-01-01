struct list_head { struct list_head *next; struct list_head *prev; };
int f(struct list_head *h) { return h->next != h && h->next == h->prev; }
