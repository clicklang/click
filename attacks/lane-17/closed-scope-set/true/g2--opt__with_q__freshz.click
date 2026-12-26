import click::separation;
verifying "g2--opt__with_q__freshz.c";
resource opt(p: struct vec*) { owns *p; owns optbuf(p->data, p->len); }
resource optbuf(d: int32*, n: int32) { if d != 0 { owns d[0..n]; } }
void f(struct vec* n, int32* q, int32* z) {
    owns opt(n);
    owns *q;
    requires separate(opt(n), memory(*z));
} by {
    with (opt(n)) {
        step();
    }
    have separate(opt(n), memory(*z)) by { close(); }
    step();
    have separate(opt(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
