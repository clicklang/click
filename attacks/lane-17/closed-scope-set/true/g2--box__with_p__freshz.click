import click::separation;
verifying "g2--box__with_p__freshz.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void f(struct box* n, int32* q, int32* z) {
    owns box(n);
    owns *q;
    requires separate(box(n), memory(*z));
} by {
    with (box(n)) {
        step();
    }
    have separate(box(n), memory(*z)) by { close(); }
    step();
    have separate(box(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
