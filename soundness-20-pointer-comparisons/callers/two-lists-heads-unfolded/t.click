verifying "t.c";
int32 eq(struct n* p, struct n* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
resource lst(n: struct n*) { if n != 0 { owns *n; owns lst(n->next); } }
int32 f(struct n* a, struct n* b) { requires a != 0 and b != 0; owns lst(a); owns lst(b); ensures result == 0 or result == 1; } by { unfold(lst(a)); unfold(lst(b)); step_until(function.exit); fold(lst(b)); fold(lst(a)); close(); }
