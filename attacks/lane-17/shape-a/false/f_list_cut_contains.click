verifying "f_list_cut_contains.c";
resource slist(p: struct n*) { if p != 0 { owns *p; owns slist(p->next); } }
void f(struct n* n, struct n* t) { owns slist(n); requires n != 0; requires t == n->next; requires t != 0; produces slist(t); ensures contains(slist(n), slist(t)); } by { unfold(slist(n)); step(); fold(slist(0)); fold(slist(n)); step_until(function.exit); close(); }
