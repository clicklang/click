verifying "t.c";
resource lst(n: struct node*) { if n != 0 { owns *n; owns lst(n->next); } }
int32 f(struct pool* p, struct node* x) { owns *p; owns lst(p->free); views *x; ensures result == 0 or result == 1; }
