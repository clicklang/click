# the last folded of two equal instances opens first

Two held `r(0)` hide `x` and `y`. They are separate instances, so opening one
leaves the other with its own pointer. The last one folded opens first.

```c filename=the_last_folded_of_two_equal_instances_opens_first.c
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

verifying "the_last_folded_of_two_equal_instances_opens_first.c";

int32 f(int32* x, int32* y) {
    consumes *x;
    consumes *y;
    ensures result == 0;
} by {
    step();
    step();
    fold(leaf(x));
    fold(r(0));
    fold(leaf(y));
    fold(r(0));
    unfold(r(0));
    unfold(leaf(y));
    step();
    fold(cell(y));
    unfold(r(0));
    unfold(leaf(x));
    fold(cell(x));
    step();
    close();
}
```

```expect
pass
```
