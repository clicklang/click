verifying "t.c";
int32 f(struct pool* p, struct node* x) { owns *p; owns *x; views (p->free)[0..1]; ensures result == 0 or result == 1; }
