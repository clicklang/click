struct list_head { struct list_head *next; struct list_head *prev; };
int f(const struct list_head *h) { return h->next == h; }
