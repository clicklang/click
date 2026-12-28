# A read beside a buffer written in part uses an equal pointer

The written start of `p` and its unwritten rest are held as one range.
`t` is held beside it.

```c filename=t.c
int f(unsigned char *p, unsigned long n, int *t, int *u) {
    return u[0] * 0;
}
```

```click
verifying "t.c";
int32 f(uint8* p, uint64 n, int32* t, int32* u) {
    requires 6 <= n;
    requires n <= 64;
    owns p[0..4];
    owns uninitialized(p[4..n]);
    owns t[0..1];
    requires u == t;
    ensures result == 0;
}
```

```expect
pass
```
