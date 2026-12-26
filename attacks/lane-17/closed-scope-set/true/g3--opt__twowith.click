import click::separation;
verifying "g3--opt__twowith.c";
resource opt(p: struct vec*) { owns *p; owns optbuf(p->data, p->len); }
resource optbuf(d: int32*, n: int32) { if d != 0 { owns d[0..n]; } }
void f(struct vec* n, struct vec* m, int32* q) {
    owns opt(n);
    owns opt(m);
    owns *q;
} by {
    with (opt(n)) {
        step();
        have separate(at(function.entry, opt(n)), opt(m)) by { close(); }
    }
    have separate(at(function.entry, opt(n)), at(function.entry, opt(m))) by { close(); }
    have separate(opt(n), opt(m)) by { close(); }
    step();
    have separate(at(function.entry, opt(n)), at(function.entry, opt(m))) by { close(); }
    step_until(function.exit);
    close();
}
