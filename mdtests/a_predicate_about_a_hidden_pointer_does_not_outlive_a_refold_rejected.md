# a predicate about a hidden pointer does not outlive the resource

`apart(b)` is true of the first `r(0)`. The second `r(0)` hides `b`. The predicate
application does not name a resource, so nothing in it shows which one it meant.
`f` returns 1.

```c filename=a_predicate_about_a_hidden_pointer_does_not_outlive_a_refold.c
int f(int *b) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
predicate apart(b: int32*) { separate(r(0), memory(*b)) }

verifying "a_predicate_about_a_hidden_pointer_does_not_outlive_a_refold.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f(int32* b) {
    consumes r(0);
    consumes *b;
    ensures result == 7;
} by {
    have apart(b) by { reveal(apart(b)); close(); }
    let { q: x } = unfold(r(0));
    fold(box(x));
    fold(cell(b));
    unfold(cell(b));
    have contains(cell(b), memory(*b)) by close();
    fold(cell(b));
    fold(r(0));
    unfold(r(0));
    have contains(r(0), cell(b)) by close();
    fold(r(0));
    have contains(r(0), cell(b)) by close();
    apply(separation::contains_trans(r(0), cell(b), memory(*b)));
    reveal(apart(b));
    have separate(r(0), memory(*b)) by close();
    apply(separation::contains_refl(memory(*b)));
    apply(separation::separate_restrict(r(0), memory(*b), memory(*b), memory(*b)));
    apply(ne(b, b));
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
