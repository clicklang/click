import click::separation;
verifying "grow1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* x) {
    owns buf(p); consumes a[1..2]; requires aligned(p, 8); requires p->d == a; requires p->n == 1;
    requires separate(buf(p), memory(*x)); requires separate(memory(a[0..2]), memory(*x));
    ensures separate(buf(p), memory(*x));
} by {
    with (buf(p)) { step(); }
    have contains(memory(*p) * memory(p->d[0..p->n]), buf(p)) by { close(); }
    have separate(memory(*p) * memory(p->d[0..p->n]), memory(*x)) by {
        apply(separation::separate_star(memory(*p), memory(p->d[0..p->n]), memory(*x)));
        close();
    }
    have contains(memory(*x), memory(*x)) by { apply(separation::contains_refl(memory(*x))); close(); }
    have separate(buf(p), memory(*x)) by {
        apply(separation::separate_restrict(memory(*p) * memory(p->d[0..p->n]), memory(*x), buf(p), memory(*x)));
        close();
    }
    step_until(function.exit); close();
}
