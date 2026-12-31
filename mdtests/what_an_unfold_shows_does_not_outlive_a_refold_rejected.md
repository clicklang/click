# What an unfold shows is not kept for the next fold

The cell `some` was opened to belongs to no later instance, so no fact says that `some` contains it once it is folded around `b`.

```c filename=t.c
int f(int *a, int *b) { return 1; }
```

```click
import click::separation;
resource cell(p: int32*) { owns *p; }
resource some(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "t.c";

theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }

int32 f(int32* a, int32* b) {
    consumes *a;
    consumes *b;
    ensures result == 7;
} by {
    fold(cell(a));
    fold(some(0));
    let { q: x } = unfold(some(0));
    unfold(cell(x));
    fold(cell(b));
    fold(some(0));
    have separate(some(0), memory(*x)) by close();
    apply(separation::contains_refl(memory(*x)));
    apply(separation::separate_restrict(some(0), memory(*x), cell(x), memory(*x)));
    apply(separation::separate_restrict(cell(x), memory(*x), memory(*x), memory(*x)));
    apply(ne(x, x));
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `some`, which hides a pointer
```
