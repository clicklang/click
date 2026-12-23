# An inlined callee cannot leave a local it writes through a field

`set` has no contract, so its body runs in the caller. The invariant is all that says
`h.p` is `&x`. The store may reach `x`, so `x` must not keep its old value: the
function returns 7 when `n` is 1.

```c filename=order.c
struct holder { int *p; };
static void set(int *p, int v) { *p = v; }
int f(int n) {
    int i;
    int x = 1;
    struct holder h;
    h.p = &x;
    for (i = 0; i < n; i++) { set(h.p, 7); }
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
        invariant h.p == &x;
        invariant x == 1;
    }
}
```

```expect
fail: implies x == 1` remained open
```
