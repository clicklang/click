# An empty range is passed beside unwritten bytes

`z` is `p`, found through two pointers that are read from memory. The facts leave
the range from `k` to `m` no byte.

```c filename=an_empty_range_is_passed_beside_unwritten_bytes.c
int g(const unsigned char *q, unsigned long k, unsigned long m) { return 0; }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long k, unsigned long m) {
    return g(z, k, m);
}
```

```click
verifying "an_empty_range_is_passed_beside_unwritten_bytes.c";
int32 g(const uint8* q, uint64 k, uint64 m) { requires k <= m; views q[k..m]; ensures result == 0; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 k, uint64 m) {
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    requires k == m;
    requires m <= 2;
    owns uninitialized(p[0..4]);
    ensures result == 0;
}
```

```expect
pass
```
