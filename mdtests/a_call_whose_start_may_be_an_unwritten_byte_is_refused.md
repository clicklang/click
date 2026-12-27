# A call whose start may be an unwritten byte is refused

The call may pass `p[3]`, which is unwritten.

```c filename=t.c
int g(const unsigned char *q, unsigned long k, unsigned long m) { return 0; }
int f(unsigned char *p, unsigned long k, unsigned long m) {
    return g(p, k, m);
}
```

```click
verifying "t.c";
int32 g(const uint8* q, uint64 k, uint64 m) {
    requires k <= m;
    views q[k..m];
    ensures result == 0;
}
int32 f(uint8* p, uint64 k, uint64 m) {
    requires 3 <= k and k <= m and m <= 6;
    owns uninitialized(p[0..4]);
    owns p[4..6];
    ensures result == 0;
}
```

```expect
fail: the caller has not initialized every byte
```
