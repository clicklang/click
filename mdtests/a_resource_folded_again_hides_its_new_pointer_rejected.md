# a resource folded again hides its new pointer

The second `r(0)` was folded around `b`, so opening it does not give the first
pointer or one apart from `b`. No fact here outlives its resource. `f` returns 1.

```c filename=a_resource_folded_again_hides_its_new_pointer.c
int f(int *b) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "a_resource_folded_again_hides_its_new_pointer.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f(int32* b) {
    consumes r(0);
    consumes *b;
    ensures result == 7;
} by {
    let { q: x } = unfold(r(0));
    unfold(cell(x));
    have contains(cell(x), memory(*x)) by close();
    fold(cell(x));
    fold(box(x));
    fold(cell(b));
    fold(r(0));
    let { q: y } = unfold(r(0));
    have separate(box(x), cell(y)) by close();
    unfold(box(x));
    have contains(box(x), cell(x)) by close();
    apply(separation::contains_refl(cell(y)));
    apply(separation::separate_restrict(box(x), cell(y), cell(x), cell(y)));
    fold(box(x));
    unfold(cell(y));
    apply(separation::contains_refl(memory(*y)));
    apply(separation::separate_restrict(cell(x), cell(y), memory(*x), memory(*y)));
    apply(ne(x, y));
    step();
    close();
}
```

```expect
fail: `ensures result == 7` failed
```
