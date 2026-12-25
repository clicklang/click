verifying "t.c";
resource ls(p: struct n*) { if p != 0 { owns uninitialized(p->v); owns p->next; owns ls(p->next); } }
int32 g(struct n* p) { owns ls(p); ensures result == result; } by { if p == 0 { step_until(function.exit); close(); } else { unfold(ls(p)); step_until(function.exit); fold(ls(p)); close(); } }
