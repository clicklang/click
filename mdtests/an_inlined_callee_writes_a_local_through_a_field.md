# An inlined callee writes a local through a field

The store through `h.p` gives `x` the value 7.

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
    ensures n == 0 or result == 7;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant h.p == &x;
        invariant i == 0 or x == 7;
    }
}
```

```expect
pass
```
