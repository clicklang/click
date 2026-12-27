# A lent resource's field is not a parameter of the same name

`give` moves the pointer field `q` of `box` to `y`. Its parameter `q` is another
pointer: were the field read as that one, `y` would keep the value 2 from before
`hide`. With the parameter renamed the program is refused the same way.

```c filename=a_lent_resource_field_is_not_a_parameter_of_the_same_name.c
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

verifying "a_lent_resource_field_is_not_a_parameter_of_the_same_name.c";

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
    ensures result == 2;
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
fail: result == 2
```
