# A local a loop writes through an integer address does not keep its value

`a` holds the address of `x`, and every pass writes 7 there. `f(1)` returns 7,
not the 1 that `x` held where the loop was entered.

```c filename=integer_address.c
int32 f(int32 n) {
    int32 x = 1;
    unsigned long a = (unsigned long)&x;
    int32 i = 0;
    while (i < n) {
        *((int32*)a) = 7;
        i++;
    }
    return x;
}
```

```click
verifying "integer_address.c";

int32 f(int32 n) {
    requires 0 <= n and n <= 5;
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed for
```
