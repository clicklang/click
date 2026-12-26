# A borrowed rest is lost by a call that takes it

Losing the prefix `p[0..k]` takes nothing of the borrowed rest. The second loss
takes the rest itself.

```c filename=t.c
void fill(unsigned char *q, unsigned long a, unsigned long b);
void take(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p, unsigned long k) {
    take(p, 0, k);
    fill(p, k, 4);
    take(p, k, 4);
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 a, uint64 b) {
    consumes uninitialized(q[a..b]);
    produces q[a..b];
}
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
fail: a call it made returned bytes of it unwritten
```
