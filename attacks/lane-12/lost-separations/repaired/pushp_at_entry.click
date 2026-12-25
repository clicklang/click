import click::separation;
verifying "pushp.c";
resource slist(p: struct node*) { if p != 0 { owns *p; owns slist(p->next); } }
struct node* push(struct node* head, struct node* n, int32 v) {
    consumes slist(head); consumes *n; requires n != 0;
    produces slist(result);
    ensures separate(memory(*n), at(function.entry, slist(head)));
} by {

    step();
    have separate(memory(*n), at(function.entry, slist(head))) by { close(); }
    step_until(function.exit);
    have separate(memory(*n), at(function.entry, slist(head))) by { close(); }
    fold(slist(n));
    close();
}
