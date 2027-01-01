verifying "t.c";
int32 f(struct pool* p, struct node* x) { views *p; views *x; ensures result == 0 or result == 1; requires p->free == x or address(p->free) != address(x); }
