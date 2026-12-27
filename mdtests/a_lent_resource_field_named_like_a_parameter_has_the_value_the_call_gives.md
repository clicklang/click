# A lent resource's field named like a parameter has the value the call gives

`give` moves the pointer field `q` of `box` to `y` and says `*y` is 9. The
parameter `q` is another pointer and does not get in the way.

```c filename=a_lent_resource_field_named_like_a_parameter_has_the_value_the_call_gives.c
void hide(int *y);
void give(int *q, int *y);
int f(int *x) {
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

verifying "a_lent_resource_field_named_like_a_parameter_has_the_value_the_call_gives.c";

extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
extern void give(int32* q, int32* y) {
    consumes stash();
    owns r: box(0);
    requires r.q == q;
    ensures r.q == y;
    ensures *y == 9;
}

int32 f(int32* x) {
    consumes *x;
    ensures result == 9;
} by {
    step_until(call(give, 0).entry);
    let b = fold(box(0), { q: x });
    step(give, { r: b });
    let { q: l } = unfold(b);
    have l == &y by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
