# A conditional view needs its range

The condition holds at the call, and the caller holds no view of `p`.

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
    requires 0 <= n and p != 0;
    ensures 0 <= result;
}
```

```expect
fail: cannot supply `views p[0..n]` at this call
```
