# two equal resources keep the pointers nested in them

`big(0)` hides a pointer through the `r(0)` it owns. Two of them stay separate,
so each opens to the pointer it was folded with, the last one first.

```c filename=two_equal_resources_keep_the_pointers_nested_in_them.c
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

verifying "two_equal_resources_keep_the_pointers_nested_in_them.c";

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
    unfold(leaf(y));
    unfold(big(0));
    unfold(r(0));
    unfold(leaf(x));
    step();
    close();
}
```

```expect
pass
```
