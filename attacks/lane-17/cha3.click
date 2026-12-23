import click::separation;
verifying "cha3.c";
resource list(p: struct node*) { if p != 0 { owns p->next; owns list(p->next); } }
int32 caller(struct node* p, const int32* slot) {
    owns list(p);
    requires separate(list(p), memory(*slot));
    ensures separate(list(p), memory(*slot));
} by {
    step();
    step();
    have separate(list(p), memory(*slot)) by close();
    step();
    close();
}
