verifying "t.c";
int32 f(struct list_head* e, struct list_head* h) { views *e; views *h; ensures result == 0 or result == 1; requires e->next == h or address(e->next) != address(h); }
