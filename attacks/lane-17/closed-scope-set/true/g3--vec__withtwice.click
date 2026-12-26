import click::separation;
verifying "g3--vec__withtwice.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void f(struct vec* n, int32* q, int32* z, int32 k) {
    owns vec(n);
    owns *q;
    requires separate(vec(n), memory(*z));
} by {
    with (vec(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, vec(n))) by { close(); }
    with (vec(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, vec(n))) by { close(); }
    have separate(at(function.entry, vec(n)), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
