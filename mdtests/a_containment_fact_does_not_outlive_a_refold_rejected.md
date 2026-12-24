# a containment fact does not outlive the resource it was about

The first `r(0)` contains `cell(x)`. The second hides `b`, and is separate from
`cell(x)`, which is held beside it. `f` returns 1.

```c filename=a_containment_fact_does_not_outlive_a_refold.c
int f(int *b) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource box(p: int32*) { owns cell(p); }

verifying "a_containment_fact_does_not_outlive_a_refold.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f(int32* b) {
    consumes *b;
    consumes r(0);
    ensures result == 7;
} by {
    let { q: x } = unfold(r(0));
    have contains(r(0), cell(x)) by close();
    fold(box(x));
    fold(cell(b));
    fold(r(0));
    unfold(box(x));
    have separate(r(0), cell(x)) by close();
    apply(separation::contains_refl(cell(x)));
    apply(separation::separate_restrict(r(0), cell(x), cell(x), cell(x)));
    unfold(cell(x));
    apply(separation::separate_restrict(cell(x), cell(x), memory(*x), memory(*x)));
    apply(ne(x, x));
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
