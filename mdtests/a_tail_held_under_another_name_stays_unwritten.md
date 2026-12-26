# A tail held under another name stays unwritten

The call returns `z[1..n]` under that name, and `z` is `p` through two stored
names. What is left under `p` ends there.

```c filename=t.c
void nop(unsigned char *q, unsigned long n) {
}

int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long n) {
    nop(z + 1, n - 1);
    int r = z[1];
    return r * 0;
}
```

```click
verifying "t.c";
void nop(uint8* q, uint64 n) {
    requires 1 <= n and n < 100;
    owns uninitialized(q[0..n]);
}

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 n) {
    requires 6 <= n and n <= 64;
    owns uninitialized(p[0..n]);
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    ensures result == 0;
}
```

```expect
fail: read of uninitialized storage
```
