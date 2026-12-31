# a packed instance does not open as another with its arguments

The `r(0)` inside `big(0)` was folded from `x`. Opening it must not give the
pointer of the other `r(0)`, which was folded from `y` and is open: that would
own `y[0]` twice, with the values 0 and 5.

```c filename=a_packed_instance_does_not_open_as_another_with_its_arguments_rejected.c
int32 f(int32 *x, int32 *y) {
    *x = 0;
    *y = 0;
    *y = 5;
    return 0;
}
```

```click
resource leaf(p: int32*) { owns *p; fact *p == 0; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
resource cell(p: int32*) { owns *p; }
resource big(k: int32) { owns r(k); }

verifying "a_packed_instance_does_not_open_as_another_with_its_arguments_rejected.c";

int32 f(int32* x, int32* y) {
    consumes *x;
    consumes *y;
    ensures result == 1;
} by {
    step();
    step();
    fold(leaf(x));
    fold(r(0));
    fold(big(0));
    fold(leaf(y));
    fold(r(0));
    unfold(r(0));
    unfold(leaf(y));
    step();
    have *y == 5 by close();
    fold(cell(y));
    unfold(big(0));
    unfold(r(0));
    unfold(leaf(y));
    have false by close();
    step();
    close();
}
```

```expect
fail: missing resource fact `owns leaf(y)`
```
