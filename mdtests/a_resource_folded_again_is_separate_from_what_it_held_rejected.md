# a fact about a resource folded again needs its name

The second `r(0)` hides `b`, so it is separate from the cell the first one held, but
`r(0)` does not say which one is meant. This true fact is refused.

```c filename=a_resource_folded_again_is_separate_from_what_it_held.c
int f(int *b) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource box(p: int32*) { owns cell(p); }

verifying "a_resource_folded_again_is_separate_from_what_it_held.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f(int32* b) {
    consumes *b;
    consumes r(0);
    ensures result == 1;
} by {
    let { q: x } = unfold(r(0));
    fold(box(x));
    fold(cell(b));
    fold(r(0));
    unfold(box(x));
    have separate(r(0), cell(x)) by close();
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
