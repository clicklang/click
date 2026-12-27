# A borrowed half is kept beside the half a call loses

The call takes `p[0..2]` and leaves it unwritten. The borrowed `p[2..4]` is no
part of that, though 64-bit bounds give the taken range no constant length.

```c filename=t.c
void take(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p) {
    take(p, 0, 2);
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
pass
```
