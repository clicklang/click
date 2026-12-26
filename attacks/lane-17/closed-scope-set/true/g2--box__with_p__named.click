import click::separation;
verifying "g2--box__with_p__named.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void f(struct box* n, int32* q, int32* z) {
    owns box(n);
    owns *q;
} by {
    with (box(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, box(n))) by { close(); }
    step();
    have separate(memory(*q), at(function.entry, box(n))) by { close(); }
    step_until(function.exit);
    close();
}
