import click::separation;
verifying "g3--ring__twowith.c";
resource ring(p: struct ring*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->head; fact p->head < p->cap; fact 0 <= p->tail; fact p->tail < p->cap; fact p->cap <= 1000; }
void f(struct ring* n, struct ring* m, int32* q) {
    owns ring(n);
    owns ring(m);
    owns *q;
} by {
    with (ring(n)) {
        step();
        have separate(at(function.entry, ring(n)), ring(m)) by { close(); }
    }
    have separate(at(function.entry, ring(n)), at(function.entry, ring(m))) by { close(); }
    have separate(ring(n), ring(m)) by { close(); }
    step();
    have separate(at(function.entry, ring(n)), at(function.entry, ring(m))) by { close(); }
    step_until(function.exit);
    close();
}
