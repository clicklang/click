# A borrowed half is not lost with the other

The call takes `p[0..3]`, so the byte `p[2]` of the borrowed half is lost.

```c filename=t.c
void take(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p) {
    p[2] = 1;
    take(p, 0, 3);
}
```

```click
verifying "t.c";
extern void take(uint8* q, uint64 a, uint64 b) {
    consumes q[a..b];
    produces uninitialized(q[a..b]);
}
void f(uint8* p) {
    consumes p[0..2];
    produces uninitialized(p[0..2]);
    owns uninitialized(p[2..4]);
}
```

```expect
fail: a call it made returned bytes of it unwritten
```
