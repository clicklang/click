verifying "t.c";
int32 f(struct list_head* h) { owns *h; ensures result == 1; }
