verifying "t.c";
int32 f(struct list_head* h) { views h->next; views *(h->next); ensures result == 0 or result == 1; requires h->next == h or address(h->next) != address(h); }
