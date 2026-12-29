# Bytes only one exit wrote are not returned written

`fill` promises to return `*x` written, but writes it only before the `break`.
When `c` is 0 the caller would get back the unwritten bytes it lent.

```c filename=fill.c
void fill(int *x, int c) {
    int i = 0;
    while (i < 2) {
        if (c) { *x = 1; break; }
        i = i + 1;
    }
}
```

```click
verifying "fill.c";

void fill(int32* x, int32 c) {
    consumes uninitialized(x[0..1]);
    produces x[0..1];
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the function produces `x[0]` as initialized memory, but has not initialized every byte of it
```
