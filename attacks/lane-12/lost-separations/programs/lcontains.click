import click::separation;
verifying "lcontains.c";
resource slist(p: struct node*) { if p != 0 { owns *p; owns slist(p->next); } }
void f(struct node* n, int32* q) { owns slist(n); owns *q; requires n != 0; ensures contains(slist(n), memory(*n)); ensures contains(slist(n), slist(n->next)); }
by { have contains(slist(n), memory(*n)) by { close(); } step(); unfold(slist(n)); step(); fold(slist(n)); have contains(slist(n), slist(n->next)) by { close(); } step_until(function.exit); close(); }
