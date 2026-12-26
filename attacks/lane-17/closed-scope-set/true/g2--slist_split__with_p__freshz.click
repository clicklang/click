import click::separation;
verifying "g2--slist_split__with_p__freshz.c";
resource slist(p: struct node*) { if p != 0 { owns p->value; owns p->next; owns slist(p->next); } }
void f(struct node* n, int32* q, int32* z) {
    owns slist(n);
    owns *q;
    requires n != 0;
    requires separate(slist(n), memory(*z));
} by {
    with (slist(n)) {
        step();
    }
    have separate(slist(n), memory(*z)) by { close(); }
    step();
    have separate(slist(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
