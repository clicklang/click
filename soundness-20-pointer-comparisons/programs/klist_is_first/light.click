verifying "t.c";
int32 f(struct list_head* e, struct list_head* h) { views *e; views *h; ensures result == 0 or result == 1; requires e->prev == h or address(e->prev) != address(h); }
