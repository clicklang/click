# A call whose start is bounded passes the bytes after unwritten ones

The unwritten bytes end at 4, and the call passes none below `k`.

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
    requires 4 <= k and k <= m and m <= 6;
    owns uninitialized(p[0..4]);
    owns p[4..6];
    ensures result == 0;
}
```

```expect
pass
```
