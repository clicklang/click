import click::separation;
verifying "g3--ring__withpt.c";
resource ring(p: struct ring*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->head; fact p->head < p->cap; fact 0 <= p->tail; fact p->tail < p->cap; fact p->cap <= 1000; }
void f(struct ring* n, int32* q, int32* z, int32 k) {
    owns ring(n);
    owns *q;
} by {
    step();
    let mid = statement(1).entry;
    with (ring(n)) {
        step();
    }
    have separate(memory(*q), at(mid, ring(n))) by { close(); }
    step_until(function.exit);
    close();
}
