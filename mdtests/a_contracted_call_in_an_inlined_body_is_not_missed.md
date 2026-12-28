# A contracted call in an inlined body is not missed

`set` writes `x` through `put`, which has a contract. After the first call `x` has no
stored value, and the second call must still be seen to change it.

```c filename=order.c
void put(int *p, int v);
static void set(int *p, int v) { put(p, v); }
struct holder { int *p; };
int f(int n) {
    int i;
    int x = 1;
    int a = 0;
    int r = 1;
    struct holder h;
    h.p = &x;
    for (i = 0; i < n; i++) {
        int *q = h.p;
        set(q, 7);
        a = x;
        set(q, 9);
        r = (a == x);
        h.p = &x;
    }
    return r;
}
```

```click
verifying "order.c";
extern void put(int32 *p, int32 v) {
    owns p[0];
    ensures p[0] == v;
}

int32 f(int32 n) {
    requires 0 <= n;
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant h.p == &x;
        invariant r == 1;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `r == 1` remained open
```
