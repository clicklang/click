verifying "t.c";
resource ls(p: struct n*) { if p != 0 { owns uninitialized(p->v); owns p->next; owns ls(p->next); } }
int32 g(struct n* p) { consumes ls(p); ensures result == result; } by { if p == 0 { step_until(function.exit); close(); } else { unfold(ls(p)); if p->next == 0 { step_until(function.exit); close(); } else { unfold(ls(p->next)); step_until(function.exit); close(); } } }
