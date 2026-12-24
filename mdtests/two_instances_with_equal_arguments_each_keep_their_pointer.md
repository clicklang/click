# two instances with equal arguments each keep their pointer

`r(0)` hides a pointer. One `r(0)` is folded from `x` and packed into `big(0)`,
and another is folded from `y`. Each opening gives the pointer its own instance
was folded with, also after the one inside `big(0)` comes back out.

```c filename=two_instances_with_equal_arguments_each_keep_their_pointer.c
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

verifying "two_instances_with_equal_arguments_each_keep_their_pointer.c";

int32 f(int32* x, int32* y) {
    consumes *x;
    consumes *y;
    ensures result == 0;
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
    fold(cell(y));
    unfold(big(0));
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
