# A caller owns other memory while a call hands back an unplaced resource

`give` hands back `box` around a pointer only its contract places. `f` still owns
`*w` across the call, so that memory is not in the box, and `y` has the value
the call gives it.

```c filename=a_caller_owns_other_memory_while_a_call_hands_back_an_unplaced_resource.c
void hide(int *y);
void give(int *z, int *y);
int f(int *x, int *w) {
    int y = 2;
    hide(&y);
    give(x, &y);
    return y;
}
```

```click
abstract resource stash();

resource box(a: int32) {
    field q: int32*;
    owns *q;
}

verifying "a_caller_owns_other_memory_while_a_call_hands_back_an_unplaced_resource.c";

extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
extern void give(int32* z, int32* y) {
    consumes stash();
    consumes *z;
    produces r: box(0);
    ensures r.q == y;
    ensures *y >= 0;
}

int32 f(int32* x, int32* w) {
    consumes *x;
    owns *w;
    ensures result >= 0;
    ensures *w == old(*w);
} by {
    step_until(call(give, 0).entry);
    let { r: b } = step(give);
    let { q: l } = unfold(b);
    have l == &y by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
