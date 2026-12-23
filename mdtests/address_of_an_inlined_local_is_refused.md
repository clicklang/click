# The address of a local returned by an inlined function is refused

The local's lifetime ends with the call, so the returned value is
indeterminate (C11 6.2.4p2). `g` has no contract, so its body
runs in the caller, which refuses the comparison.

```c filename=t.c
static int *g(void) {
    int x = 1;
    return &x;
}
int f(void) {
    int *p = g();
    return p != 0;
}
```

```click
verifying "t.c";

int32 f() {
    ensures result == 1;
}
```

```expect
fail: use of a pointer to a local object whose lifetime has ended
```
