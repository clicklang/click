# A piece split at a variable stays unwritten

The call returns `z[k]` under that name, and `z` is `p` through two stored
names. What is left under `p` starts where the clause did and ends at `k`,
which looks like a whole range of unknown length.

```c filename=t.c
void nop(unsigned char *q) {
}

int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long n, unsigned long k) {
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

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 n, uint64 k) {
    requires 0 < k;
    requires k < n;
    requires n < 64;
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
