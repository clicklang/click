# two equal resources do not swap the pointers nested in them

The last `big(0)` folded holds `y`, not `x`.

```c filename=two_equal_resources_do_not_swap_the_pointers_nested_in_them_rejected.c
int32 f(int32 *x, int32 *y) {
    *x = 0;
    *y = 0;
    return 0;
}
```

```click
resource leaf(p: int32*) { owns *p; fact *p == 0; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
resource big(k: int32) { owns r(k); }

verifying "two_equal_resources_do_not_swap_the_pointers_nested_in_them_rejected.c";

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
    fold(big(0));
    unfold(big(0));
    unfold(r(0));
    unfold(leaf(x));
    step();
    close();
}
```

```expect
fail: missing resource fact `owns leaf(x)`
```
