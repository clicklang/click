struct list_head { struct list_head *next; struct list_head *prev; };
int f(struct list_head *h) { h->next = h; h->prev = h; return h->next == h; }
