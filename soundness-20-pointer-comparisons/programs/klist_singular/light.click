verifying "t.c";
int32 f(struct list_head* h) { views *h; ensures result == 0 or result == 1; requires h->next == h or address(h->next) != address(h); requires h->next == h->prev or address(h->next) != address(h->prev); }
