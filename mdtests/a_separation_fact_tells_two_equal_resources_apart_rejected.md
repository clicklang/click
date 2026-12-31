# a separation fact tells two equal resources apart

Two `r(0)` are held, and they are separate from each other. The one that is opened
contains `cell(x)`. The other does not, so nothing makes `cell(x)` separate from
itself. `f` returns 1.

```c filename=a_separation_fact_tells_two_equal_resources_apart.c
int f(void) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "a_separation_fact_tells_two_equal_resources_apart.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f() {
    consumes r(0);
    consumes r(0);
    ensures result == 7;
} by {
    have separate(r(0), r(0)) by close();
    let { q: x } = unfold(r(0));
    have contains(r(0), cell(x)) by close();
    apply(separation::separate_restrict(r(0), r(0), cell(x), cell(x)));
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
