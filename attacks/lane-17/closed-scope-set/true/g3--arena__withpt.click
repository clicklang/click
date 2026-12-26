import click::separation;
verifying "g3--arena__withpt.c";
resource arena(p: struct arena*) { owns *p; owns p->base[0..p->cap]; fact 0 <= p->used; fact p->used <= p->cap; fact p->cap <= 1000; }
void f(struct arena* n, int32* q, int32* z, int32 k) {
    owns arena(n);
    owns *q;
} by {
    step();
    let mid = statement(1).entry;
    with (arena(n)) {
        step();
    }
    have separate(memory(*q), at(mid, arena(n))) by { close(); }
    step_until(function.exit);
    close();
}
