# A range partly filled under another name stays unwritten

`z` is `p`, and `fill` stops before `z[m]`.

```c filename=t.c
void fill(unsigned char *q, unsigned long n);

int f(unsigned char *p, unsigned char *z, unsigned char **o, unsigned char **oo, unsigned long m, unsigned long n) {
    fill(z, m);
    return z[m];
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 n) {
    requires n < 100;
    consumes uninitialized(q[0..n]);
    produces q[0..n];
}

int32 f(uint8* p, uint8* z, uint8** o, uint8** oo, uint64 m, uint64 n) {
    requires m < n and n < 100;
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    owns o[0..1];
    consumes uninitialized(p[0..n]);
    ensures result == result;
} by {
    have z == p by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
