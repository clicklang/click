# A backward `goto` carries an address to an earlier call

The `goto` form of the loop in
`an_address_taken_later_in_a_loop_reaches_an_earlier_call.md`. The invariant for
`r` holds in one evaluation order only.

```c filename=order.c
static int bump(int *p) { *p = 5; return 1; }
int f(int i, int x, int r, int *q) {
again:
    if (i > 0) {
        if (i == 1) { r = x + bump(q); }
        q = &x;
        i--;
        goto again;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f(int32 i, int32 x, int32 r, int32* q) {
    requires i == 2 and x == 1 and r == 6;
    ensures result == 6;
} by {
    loop {
        invariant 0 <= i and i <= 2;
        invariant i == 1 implies q == &x;
        invariant i >= 1 implies x == 1;
        invariant r == 6;
        decreases i;
    }
    close();
}
```

```expect
fail: the call leaves `x`, read in the other operand, unchanged
```
