# A view that may be empty does not make its pointer live

With `n == 0` the caller may pass any pointer, such as one to a freed block or
an ended local. `x` can have that address, so `a[0..1]` is not separate from it.

```c filename=t.c
int f(int *a, int n) {
    int x = 0;
    int *q = &x;
    *q = 1;
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32 *a, int32 n) {
    requires 0 <= n;
    views a[0..n];
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    have separate(memory(a[0..1]), memory(q[0..1])) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(memory(a[0..1]), memory(q[0..1]))`
```
