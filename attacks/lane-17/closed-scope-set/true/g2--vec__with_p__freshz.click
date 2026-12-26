import click::separation;
verifying "g2--vec__with_p__freshz.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void f(struct vec* n, int32* q, int32* z) {
    owns vec(n);
    owns *q;
    requires separate(vec(n), memory(*z));
} by {
    with (vec(n)) {
        step();
    }
    have separate(vec(n), memory(*z)) by { close(); }
    step();
    have separate(vec(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
