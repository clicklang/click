# An unwritten buffer is not viewed after another is filled

`fill` writes `p`. Nobody wrote `y[h]`.

```c filename=t.c
void fill(unsigned char *q, unsigned long n);
void look(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p, unsigned char *y, unsigned long h, unsigned long n) {
    fill(p, n);
    look(y, h, n);
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 n) { consumes uninitialized(q[0..n]); produces q[0..n]; }
extern void look(uint8* q, uint64 a, uint64 b) { views q[a..b]; }
void f(uint8* p, uint8* y, uint64 h, uint64 n) {
    requires h < n;
    consumes uninitialized(p[0..n]);
    produces p[0..n];
    owns uninitialized(y[0..n]);
}
```

```expect
fail: has not initialized every byte of it
```
