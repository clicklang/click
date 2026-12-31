# An unknown quantity may be zero

`unfold` exposes a nonnegative quantity. Reading the cell needs a positive one.

```c filename=quantity.c
int first(int *p) { return *p; }
```

```click
verifying "quantity.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*) {
    field amount: int32;
    owns amount of cell(p);
}
int32 first(int32* p) {
    owns s: bundle(p);
    ensures 0 == 0;
} by {
    let { amount: n } = unfold(s);
    have 0 <= n;
    step_until(function.exit);
    let s = fold(bundle(p), { amount: n });
    close();
}
```

```expect
fail: missing resource fact `views p[0]`
```
