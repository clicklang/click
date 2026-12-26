import click::separation;
verifying "g3--box__withpt.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void f(struct box* n, int32* q, int32* z, int32 k) {
    owns box(n);
    owns *q;
} by {
    step();
    let mid = statement(1).entry;
    with (box(n)) {
        step();
    }
    have separate(memory(*q), at(mid, box(n))) by { close(); }
    step_until(function.exit);
    close();
}
