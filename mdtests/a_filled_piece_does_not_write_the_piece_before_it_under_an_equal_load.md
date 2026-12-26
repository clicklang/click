# A filled piece does not write the piece before it under an equal load

`z` is `p` only through two stored pointers. A call fills `p[k..n]`; nothing
writes `z[0..k]`, so `p[0..n]` cannot be handed back as written.

```c filename=fill.c
void fill(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p, unsigned char *z, unsigned char **o, unsigned char **oo, unsigned long k, unsigned long n) {
    fill(p, k, n);
}
```

```click
verifying "fill.c";

extern void fill(uint8* q, uint64 a, uint64 b) {
    consumes uninitialized(q[a..b]);
    produces q[a..b];
}

void f(uint8* p, uint8* z, uint8** o, uint8** oo, uint64 k, uint64 n) {
    owns o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    requires k <= n;
    requires n <= 5;
    consumes uninitialized(p[k..n]);
    consumes uninitialized(z[0..k]);
    produces p[0..n];
}
```

```expect
fail: has not initialized every byte of it
```
