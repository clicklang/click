verifying "11_mem.c";
resource part(n: struct h*, d: int32*) { field tag: int32; owns *n; owns d[0..n->len]; }
resource vec(n: struct h*, d: int32*) { owns c: part(n, d); }
void f(struct h* n, int32* d, int32* slot, int32* q) {
 owns *q;
    owns vec(n, d);
    consumes d[1..2];
    requires n->len == 1;
    requires slot == &d[1];
    requires separate(vec(n, d), memory(*slot));
} by {
    let { c: c } = unfold(vec(n, d));
    unfold(c);
    step();
    fold(c);
    fold(vec(n, d), { c: c });
    step();
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
