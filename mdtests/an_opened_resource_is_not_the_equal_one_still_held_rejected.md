# an opened resource is not the equal one still held

Two `r(0)` are held. The opened one contains `cell(x)`, and the other is separate
from it. No single `r(0)` does both. `f` returns 1.

```c filename=an_opened_resource_is_not_the_equal_one_still_held.c
int f(void) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "an_opened_resource_is_not_the_equal_one_still_held.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f() {
    consumes r(0);
    consumes r(0);
    ensures result == 7;
} by {
    let { q: x } = unfold(r(0));
    have contains(r(0), cell(x)) by close();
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
