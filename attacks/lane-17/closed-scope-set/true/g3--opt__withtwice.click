import click::separation;
verifying "g3--opt__withtwice.c";
resource opt(p: struct vec*) { owns *p; owns optbuf(p->data, p->len); }
resource optbuf(d: int32*, n: int32) { if d != 0 { owns d[0..n]; } }
void f(struct vec* n, int32* q, int32* z, int32 k) {
    owns opt(n);
    owns *q;
    requires separate(opt(n), memory(*z));
} by {
    with (opt(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, opt(n))) by { close(); }
    with (opt(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, opt(n))) by { close(); }
    have separate(at(function.entry, opt(n)), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
