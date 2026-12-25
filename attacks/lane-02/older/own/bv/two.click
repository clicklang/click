resource table(t: struct table*) {
    field size: int32;
    owns t->data;
    owns t->used;
    owns t->size;
    owns t->used[0..t->size];
    fact t->size == size;
    fact 0 < size;
}
verifying "bv.c";
int32 touch(struct table* a, struct table* b, struct pt v, int32* q, int32 n) {
    requires 0 < n and n < 100;
    owns q[0..n];
    consumes x: table(a);
    consumes y: table(b);
    ensures result == v.y;
    ensures q[0] == v.x;
} by {
    have viewable(q[0..n]) by close();
    let { size: m } = unfold(x);
    let { size: k } = unfold(y);
    have viewable(q[0..n]) by close();
    step_until(function.exit);
    close();
}
