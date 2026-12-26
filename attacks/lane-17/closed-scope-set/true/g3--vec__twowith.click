import click::separation;
verifying "g3--vec__twowith.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void f(struct vec* n, struct vec* m, int32* q) {
    owns vec(n);
    owns vec(m);
    owns *q;
} by {
    with (vec(n)) {
        step();
        have separate(at(function.entry, vec(n)), vec(m)) by { close(); }
    }
    have separate(at(function.entry, vec(n)), at(function.entry, vec(m))) by { close(); }
    have separate(vec(n), vec(m)) by { close(); }
    step();
    have separate(at(function.entry, vec(n)), at(function.entry, vec(m))) by { close(); }
    step_until(function.exit);
    close();
}
