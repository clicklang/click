import click::separation;
verifying "grow0.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* x) {
    owns buf(p); consumes a[1..2]; requires aligned(p, 8); requires p->d == a; requires p->n == 1;
    requires separate(buf(p), memory(*x)); requires separate(memory(a[0..2]), memory(*x));
    ensures separate(buf(p), memory(*x));
} by {
    with (buf(p)) { step(); }
    step_until(function.exit); close();
}
