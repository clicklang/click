# An undecided conditional borrow needs its range

`p` may be nonnull, and the caller holds no view of it.

```c filename=t.c
int peek(const int *p, int n);
int f(const int *p, int n) { return peek(p, n); }
```

```click
verifying "t.c";

extern int32 peek(const int32 *p, int32 n) {
    requires 0 <= n;
    if p != 0 {
        views p[0..n];
    }
    ensures 0 <= result;
}

int32 f(const int32 *p, int32 n) {
    requires 0 <= n;
    ensures 0 <= result;
}
```

```expect
fail: cannot supply `views p[0..n]` at this call
```
