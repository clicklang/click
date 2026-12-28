# A filled buffer is viewed in part beside an unwritten one

`fill` returns `p[0..n]` as an owner and a view of it. Both are the same
bytes, and none of `y`'s.

```c filename=t.c
void fill(unsigned char *q, unsigned long n);
void look(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p, unsigned char *y, unsigned long h, unsigned long n) {
    fill(p, n);
    look(p, h, n);
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 n) { consumes uninitialized(q[0..n]); produces q[0..n]; }
extern void look(uint8* q, uint64 a, uint64 b) { views q[a..b]; }
void f(uint8* p, uint8* y, uint64 h, uint64 n) {
    requires h <= n;
    consumes uninitialized(p[0..n]);
    produces p[0..n];
    owns uninitialized(y[0..n]);
}
```

```expect
pass
```
