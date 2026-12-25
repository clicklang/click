verifying "t_list_contains_value.c";
resource slist(p: struct n*) { if p != 0 { owns *p; owns slist(p->next); } }
void f(struct n* n, int32* q) { owns slist(n); owns *q; requires n != 0; } by { unfold(slist(n)); step(); fold(slist(n)); have contains(slist(n), slist(n->next)) by { close(); } have contains(slist(n), memory(*n)) by { close(); } step_until(function.exit); close(); }
