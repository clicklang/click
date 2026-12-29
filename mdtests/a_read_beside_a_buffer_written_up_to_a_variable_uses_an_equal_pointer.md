# A read beside a buffer written up to a variable uses an equal pointer

The written start of `p` and its unwritten rest are held as one range.
`t` is held beside it.

```c filename=t.c
int f(unsigned char *p, int n, int m, int *t, int *u) {
    return u[0] * 0;
}
```

```click
verifying "t.c";
int32 f(uint8* p, int32 n, int32 m, int32* t, int32* u) {
    requires 6 <= n;
    requires n <= 64;
    requires 1 <= m;
    requires m < n;
    owns p[0..m];
    owns uninitialized(p[m..n]);
    owns t[0..1];
    requires u == t;
    ensures result == 0;
}
```

```expect
pass
```
