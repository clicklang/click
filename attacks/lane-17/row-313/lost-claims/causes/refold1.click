import click::separation;
verifying "refold1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* x) {
    owns buf(p); requires aligned(p, 8); requires p->n == 1;
    requires contains(buf(p), memory(*x));
    ensures contains(buf(p), memory(*x));
} by {
    with (buf(p)) { step(); }
    have contains(buf(p), memory(*x)) by { apply(separation::contains_trans(buf(p), at(function.entry, buf(p)), memory(*x))); close(); }
    step_until(function.exit); close();
}
