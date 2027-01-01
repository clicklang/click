verifying "t.c";
int32 f(struct pool* p, struct node* x) { owns *p; owns *x; ensures result == 0 or result == 1; }
