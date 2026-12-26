# A borrowed rest is kept beside a prefix a call loses

The two halves meet at `k`, whatever it is: the taken range ends where the
borrowed one starts.

```c filename=t.c
void take(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p, unsigned long k) {
    take(p, 0, k);
}
```

```click
verifying "t.c";
extern void take(uint8* q, uint64 a, uint64 b) {
    consumes q[a..b];
    produces uninitialized(q[a..b]);
}
void f(uint8* p, uint64 k) {
    requires k <= 4;
    consumes p[0..k];
    produces uninitialized(p[0..k]);
    owns uninitialized(p[k..4]);
}
```

```expect
pass
```
