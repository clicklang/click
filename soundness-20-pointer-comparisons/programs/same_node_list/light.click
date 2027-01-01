verifying "t.c";
resource lst(n: struct node*) { if n != 0 { owns *n; owns lst(n->next); } }
int32 f(struct node* a, struct node* b) { owns lst(a); owns lst(b); ensures result == 0 or result == 1; requires a == b or address(a) != address(b); }
