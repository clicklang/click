# Comparing a pointer to an ended local is refused

`x` is gone when the pointer is compared, so the pointer's value is
indeterminate (C11 6.2.4p2).

```c filename=t.c
int f(int c) {
    int *p = 0;
    int *q = 0;
    if (c > 0) {
        int x = 1;
        p = &x;
        q = p;
    }
    return p == q;
}
```

```click
verifying "t.c";

int32 f(int32 c) {
    requires c > 0;
    ensures result == 1;
}
```

```expect
fail: use of a pointer to a local object whose lifetime has ended
```
