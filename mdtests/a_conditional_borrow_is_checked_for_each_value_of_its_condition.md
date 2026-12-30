# A conditional borrow is checked for each value of its condition

Nothing says whether `p` is null. The call lends the range where it is not, and
nothing where it is.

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
    views p[0..n];
    ensures 0 <= result;
}
```

```expect
pass
```
