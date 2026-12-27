# A contract's `sizeof` of 2 GiB or more is C's

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
unsigned long f(void) { return sizeof(struct b); }
long g(long n) { if (n == (long)sizeof(struct b)) return 0; return 1; }
```

```click
verifying "run.c";

uint64 f() {
    ensures result == sizeof(struct b);
    ensures result == 2400000008u64;
}
int64 g(int64 n) {
    requires n == 2400000008i64;
    ensures result == 0;
}
```

```expect
pass
```
