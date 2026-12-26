import click::separation;
verifying "refold0.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* x) {
    owns buf(p); requires aligned(p, 8); requires p->n == 1;
    requires contains(buf(p), memory(*x));
    ensures contains(buf(p), memory(*x));
} by {
    with (buf(p)) { step(); }
    step_until(function.exit); close();
}
