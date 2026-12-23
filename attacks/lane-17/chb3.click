import click::separation;
verifying "chb3.c";
resource list(p: struct node*) { if p != 0 { owns p->next; owns list(p->next); } }
int32 f(struct node* p, struct node* q, int32* slot) {
    requires p != 0;
    requires p->next == 0;
    owns list(p);
    consumes list(q);
    requires separate(list(p), memory(*slot));
    ensures separate(list(p), memory(*slot));
} by {
    unfold(list(p));
    step();
    fold(list(p));
    have separate(list(p), memory(*slot)) by close();
    step();
    close();
}
