resource table(t: struct table*) {
    field size: int32;
    owns t->data;
    owns t->used;
    owns t->size;
    owns t->used[0..t->size];
    fact t->size == size;
    fact 0 < size;
}
verifying "bad.c";
void touch(struct pair* p) {
    owns *p;
    consumes x: table(old(p->a));
    consumes y: table(old(p->b));
    ensures old(p->b)->size == old(p->b->size);
} by {
    let { size: m } = unfold(x);
    let { size: n } = unfold(y);
    step_until(function.exit);
    close();
}
