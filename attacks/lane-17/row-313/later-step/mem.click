verifying "mem.c";
resource part(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { owns c: part(n, d); }
void f(int32* n, int32* d, int32* slot, int32* q) {
 owns *q;
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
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
