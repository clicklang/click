import click::separation;
verifying "cha6.c";
resource list(p: struct node*) { if p != 0 { owns p->next; owns list(p->next); } }
int32 caller(struct node* p, const int32* slot, int32* r) {
    owns list(p);
    owns *r;
    requires separate(list(p), memory(*slot));
    ensures separate(list(p), memory(*slot));
} by {
    step();
    have separate(list(p), memory(*slot)) by close();
    step();
    close();
}
