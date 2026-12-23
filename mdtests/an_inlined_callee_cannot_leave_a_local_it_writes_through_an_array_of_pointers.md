# An inlined callee cannot leave a local it writes through an array of pointers

The invariant is all that says `a[1]` is `&x`, and `set` writes through it.

```c filename=order.c
static void set(int *p, int v) { *p = v; }
int f(int n) {
    int i;
    int x = 1;
    int *a[2];
    a[0] = &x;
    a[1] = &x;
    for (i = 0; i < n; i++) { set(a[1], 7); }
    return x;
}
```

```click
verifying "order.c";
int32 f(int32 n) {
    requires 0 <= n;
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant a[1] == &x;
        invariant x == 1;
    }
}
```

```expect
fail: implies x == 1` remained open
```
