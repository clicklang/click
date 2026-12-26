import click::separation;
verifying "swap1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
extern void swp(struct s* p, struct s* q) { owns *p; owns *q; ensures p->d == old(q->d); ensures q->d == old(p->d); ensures p->n == old(q->n); ensures q->n == old(p->n); }
void f(struct s* p, struct s* q, int32* x) {
    owns buf(p); owns buf(q); requires aligned(p, 8); requires aligned(q, 8);
    requires p->n == 1; requires q->n == 1;
    requires separate(buf(p), memory(*x)); requires separate(buf(q), memory(*x));
    ensures separate(buf(q), memory(*x));
} by {
    with (buf(p)) { with (buf(q)) { step(); } }
    have contains(memory(*q) * memory(q->d[0..q->n]), buf(q)) by { close(); }
    have separate(memory(*q) * memory(q->d[0..q->n]), memory(*x)) by {
        apply(separation::separate_star(memory(*q), memory(q->d[0..q->n]), memory(*x)));
        close();
    }
    have contains(memory(*x), memory(*x)) by { apply(separation::contains_refl(memory(*x))); close(); }
    have separate(buf(q), memory(*x)) by {
        apply(separation::separate_restrict(memory(*q) * memory(q->d[0..q->n]), memory(*x), buf(q), memory(*x)));
        close();
    }
    step_until(function.exit); close();
}
