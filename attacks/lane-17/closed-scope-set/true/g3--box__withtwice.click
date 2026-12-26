import click::separation;
verifying "g3--box__withtwice.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void f(struct box* n, int32* q, int32* z, int32 k) {
    owns box(n);
    owns *q;
    requires separate(box(n), memory(*z));
} by {
    with (box(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, box(n))) by { close(); }
    with (box(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, box(n))) by { close(); }
    have separate(at(function.entry, box(n)), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
