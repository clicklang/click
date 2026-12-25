verifying "f_list_push_separate.c";
resource slist(p: struct n*) { if p != 0 { owns *p; owns slist(p->next); } }
void f(struct n* n, struct n* t) { owns slist(n); consumes slist(t); requires n != 0; requires t != 0; requires n->next == 0; ensures separate(slist(n), memory(*t)); } by { have separate(slist(n), slist(t)) by { close(); } have contains(slist(t), memory(*t)) by { observe(slist(t)); close(); } have separate(slist(n), memory(*t)) by { close(); } unfold(slist(n)); step(); fold(slist(n)); step_until(function.exit); close(); }
