verifying "t.c";
import click::separation;
resource bag(h: struct h*) { owns h->p; owns *(h->p); }
theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }
int32 f(struct h* h, int32* q, int32* o) { requires h->p == o; consumes bag(h); consumes *q; ensures 0 == 1; } by {
    have contains(bag(h), memory(*o)) by { close(); }
    unfold(bag(h)); step(); fold(bag(h));
    have separate(bag(h), memory(*o)) by { close(); }
    apply(separation::contains_refl(memory(*o)));
    apply(separation::separate_restrict(bag(h), memory(*o), memory(*o), memory(*o)));
    apply(ne(o, o));
    step_until(function.exit); close();
}
