import click::separation;
verifying "g3--box__twowith.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void f(struct box* n, struct box* m, int32* q) {
    owns box(n);
    owns box(m);
    owns *q;
} by {
    with (box(n)) {
        step();
        have separate(at(function.entry, box(n)), box(m)) by { close(); }
    }
    have separate(at(function.entry, box(n)), at(function.entry, box(m))) by { close(); }
    have separate(box(n), box(m)) by { close(); }
    step();
    have separate(at(function.entry, box(n)), at(function.entry, box(m))) by { close(); }
    step_until(function.exit);
    close();
}
