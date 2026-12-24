# a separation fact does not outlive the resource it was about

`r(0)` first hides `a`, and is separate from `b`. The second `r(0)` hides `b`. A
fact about the first says nothing of the second. `f` returns 1.

```c filename=a_separation_fact_does_not_outlive_a_refold.c
int f(int *a, int *b) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource box(p: int32*) { owns cell(p); }

verifying "a_separation_fact_does_not_outlive_a_refold.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f(int32* a, int32* b) {
    consumes *a;
    consumes *b;
    ensures result == 7;
} by {
    fold(cell(a));
    fold(r(0));
    have separate(r(0), memory(*b)) by close();
    let { q: x } = unfold(r(0));
    fold(box(x));
    fold(cell(b));
    fold(r(0));
    have separate(r(0), memory(*b)) by close();
    let { q: y } = unfold(r(0));
    apply(separation::contains_refl(memory(*b)));
    apply(separation::separate_restrict(r(0), memory(*b), cell(y), memory(*b)));
    unfold(cell(y));
    apply(separation::separate_restrict(cell(y), memory(*b), memory(*y), memory(*b)));
    apply(ne(y, b));
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
