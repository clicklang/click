import click::separation;
verifying "move0.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* b, int32* x) {
    owns buf(p); consumes b[0..1]; requires aligned(p, 8); requires p->n == 1;
    requires separate(buf(p), memory(*x)); requires separate(memory(b[0..1]), memory(*x));
    ensures separate(buf(p), memory(*x));
} by {
    with (buf(p)) { step(); }
    step_until(function.exit); close();
}
