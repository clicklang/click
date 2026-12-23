# A `goto` cycle may take an address after a call that keeps the local



```c filename=order.c
static int id(int a) { return a; }
static int get(int *p) { return *p; }
int f(int i, int x, int r) {
again:
    if (i > 0) {
        r = x + id(2);
        get(&x);
        i--;
        goto again;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f(int32 i, int32 x, int32 r) {
    requires i == 2 and x == 1 and r == 3;
    ensures result == 3;
} by {
    loop {
        invariant 0 <= i and i <= 2;
        invariant x == 1;
        invariant r == 3;
        decreases i;
    }
    close();
}
```

```expect
pass
```
