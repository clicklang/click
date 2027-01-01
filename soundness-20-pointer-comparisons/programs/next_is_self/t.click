verifying "t.c";
resource lst(n: struct node*) { if n != 0 { owns *n; owns lst(n->next); } }
int32 f(struct node* a) { requires a != 0; owns lst(a); ensures result == 0 or result == 1; } by { unfold(lst(a)); step_until(function.exit); fold(lst(a)); close(); }
