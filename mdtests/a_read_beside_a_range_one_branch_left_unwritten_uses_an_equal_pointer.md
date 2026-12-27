# A read beside a range one branch left unwritten uses an equal pointer

`t` is held beside `p[0..n]` on both paths.

```c filename=t.c
void lose(unsigned char *q, unsigned long n);

int f(unsigned char *p, unsigned long n, int b, int *t, int *u) {
    if (b) {
        lose(p, n);
    }
    return u[0] * 0;
}
```

```click
verifying "t.c";
extern void lose(uint8* q, uint64 n) {
    requires n < 100;
    consumes q[0..n];
    produces uninitialized(q[0..n]);
}

int32 f(uint8* p, uint64 n, int32 b, int32* t, int32* u) {
    requires n < 64;
    consumes p[0..n];
    owns t[0..1];
    requires u == t;
    ensures result == 0;
}
```

```expect
pass
```
