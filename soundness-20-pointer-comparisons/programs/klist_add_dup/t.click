verifying "t.c";
int32 f(struct list_head* n, struct list_head* p, struct list_head* x) { owns *n; views *p; views *x; ensures result == 0 or result == 1; }
