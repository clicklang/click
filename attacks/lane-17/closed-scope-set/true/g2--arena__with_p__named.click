import click::separation;
verifying "g2--arena__with_p__named.c";
resource arena(p: struct arena*) { owns *p; owns p->base[0..p->cap]; fact 0 <= p->used; fact p->used <= p->cap; fact p->cap <= 1000; }
void f(struct arena* n, int32* q, int32* z) {
    owns arena(n);
    owns *q;
} by {
    with (arena(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, arena(n))) by { close(); }
    step();
    have separate(memory(*q), at(function.entry, arena(n))) by { close(); }
    step_until(function.exit);
    close();
}
