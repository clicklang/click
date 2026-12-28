# A piece of a range both branches left unwritten stays unwritten

Each branch leaves `p[0..n]` unwritten by a call of its own. The piece at `k`
comes back under another name.

```c filename=t.c
void nop(unsigned char *q) {
}
void lose(unsigned char *q, unsigned long n);

int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long n, unsigned long k, int b) {
    if (b) {
        lose(p, n);
    } else {
        lose(p, n);
    }
    nop(z + k);
    int r = z[k];
    return r * 0;
}
```

```click
verifying "t.c";
void nop(uint8* q) {
    owns uninitialized(q[0..1]);
}

extern void lose(uint8* q, uint64 n) {
    requires n < 100;
    consumes q[0..n];
    produces uninitialized(q[0..n]);
}

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 n, uint64 k, int32 b) {
    requires 0 < k;
    requires k < n;
    requires n < 64;
    consumes p[0..n];
    produces uninitialized(p[0..n]);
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
