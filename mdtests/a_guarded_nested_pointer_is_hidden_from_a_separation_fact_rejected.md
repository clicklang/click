# A separation fact about a resource that hides a pointer further down

`out` binds no pointer. It owns `some` under a guard, so its arguments do not say what it covers, and the fact would hold after both were folded around `b`.

```c filename=t.c
int f(int *a, int *b) { return 1; }
```

```click
import click::separation;
resource cell(p: int32*) { owns *p; }
resource some(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource out(k: int32) { if k == 0 { owns some(k); } }

verifying "t.c";

theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }

int32 f(int32* a, int32* b) {
    consumes *a;
    consumes *b;
    ensures result == 7;
} by {
    fold(cell(a));
    fold(some(0));
    fold(out(0));
    have separate(out(0), memory(*b)) by close();
    unfold(out(0));
    let { q: x } = unfold(some(0));
    unfold(cell(x));
    fold(cell(b));
    fold(some(0));
    fold(out(0));
    unfold(out(0));
    let { q: y } = unfold(some(0));
    apply(separation::contains_refl(memory(*b)));
    apply(separation::separate_restrict(out(0), memory(*b), some(0), memory(*b)));
    apply(separation::separate_restrict(some(0), memory(*b), cell(y), memory(*b)));
    unfold(cell(y));
    apply(separation::separate_restrict(cell(y), memory(*b), memory(*y), memory(*b)));
    apply(ne(y, b));
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `out`, which hides a pointer
```
