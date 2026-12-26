import click::separation;
verifying "g3--arena__withtwice.c";
resource arena(p: struct arena*) { owns *p; owns p->base[0..p->cap]; fact 0 <= p->used; fact p->used <= p->cap; fact p->cap <= 1000; }
void f(struct arena* n, int32* q, int32* z, int32 k) {
    owns arena(n);
    owns *q;
    requires separate(arena(n), memory(*z));
} by {
    with (arena(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, arena(n))) by { close(); }
    with (arena(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, arena(n))) by { close(); }
    have separate(at(function.entry, arena(n)), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
