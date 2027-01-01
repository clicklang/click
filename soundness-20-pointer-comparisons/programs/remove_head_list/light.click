verifying "t.c";
resource lst(n: struct node*) { if n != 0 { owns *n; owns lst(n->next); } }
int32 f(struct node* h, struct node* t) { owns lst(h); views *t; ensures result == 0 or result == 1; requires h == t or address(h) != address(t); }
