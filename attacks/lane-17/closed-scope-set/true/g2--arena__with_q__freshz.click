import click::separation;
verifying "g2--arena__with_q__freshz.c";
resource arena(p: struct arena*) { owns *p; owns p->base[0..p->cap]; fact 0 <= p->used; fact p->used <= p->cap; fact p->cap <= 1000; }
void f(struct arena* n, int32* q, int32* z) {
    owns arena(n);
    owns *q;
    requires separate(arena(n), memory(*z));
} by {
    with (arena(n)) {
        step();
    }
    have separate(arena(n), memory(*z)) by { close(); }
    step();
    have separate(arena(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
