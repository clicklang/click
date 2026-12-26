import click::separation;
verifying "g3--opt__withpt.c";
resource opt(p: struct vec*) { owns *p; owns optbuf(p->data, p->len); }
resource optbuf(d: int32*, n: int32) { if d != 0 { owns d[0..n]; } }
void f(struct vec* n, int32* q, int32* z, int32 k) {
    owns opt(n);
    owns *q;
} by {
    step();
    let mid = statement(1).entry;
    with (opt(n)) {
        step();
    }
    have separate(memory(*q), at(mid, opt(n))) by { close(); }
    step_until(function.exit);
    close();
}
