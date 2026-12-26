import click::separation;
verifying "g4--slist_q_relink__FALSE.c";
resource slist(p: struct node*) { if p != 0 { owns *p; owns slist(p->next); } }
void f(struct node* n, int32* q, int32* z, struct node* m) {
owns slist(n);
owns *q;
requires n != 0; consumes slist(m);
produces slist(old(n->next));
requires separate(slist(n), memory(*z));
ensures separate(slist(n), memory(*z));
} by {
unfold(slist(n));
step();
step();
fold(slist(n));
step_until(function.exit);
close();
}
