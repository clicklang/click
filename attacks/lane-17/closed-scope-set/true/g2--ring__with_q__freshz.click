import click::separation;
verifying "g2--ring__with_q__freshz.c";
resource ring(p: struct ring*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->head; fact p->head < p->cap; fact 0 <= p->tail; fact p->tail < p->cap; fact p->cap <= 1000; }
void f(struct ring* n, int32* q, int32* z) {
    owns ring(n);
    owns *q;
    requires separate(ring(n), memory(*z));
} by {
    with (ring(n)) {
        step();
    }
    have separate(ring(n), memory(*z)) by { close(); }
    step();
    have separate(ring(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
