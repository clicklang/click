import click::separation;
verifying "g3--arena__twowith.c";
resource arena(p: struct arena*) { owns *p; owns p->base[0..p->cap]; fact 0 <= p->used; fact p->used <= p->cap; fact p->cap <= 1000; }
void f(struct arena* n, struct arena* m, int32* q) {
    owns arena(n);
    owns arena(m);
    owns *q;
} by {
    with (arena(n)) {
        step();
        have separate(at(function.entry, arena(n)), arena(m)) by { close(); }
    }
    have separate(at(function.entry, arena(n)), at(function.entry, arena(m))) by { close(); }
    have separate(arena(n), arena(m)) by { close(); }
    step();
    have separate(at(function.entry, arena(n)), at(function.entry, arena(m))) by { close(); }
    step_until(function.exit);
    close();
}
