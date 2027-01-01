verifying "t.c";
int32 f(struct list_head const* h) { views *h; ensures result == 0 or result == 1; requires h->next == h or address(h->next) != address(h); }
