# A call cannot own and view an overlap of one symbolic buffer

The view starts at the last byte the call owns.

```c filename=parts.c
void fill(unsigned char *p, unsigned long n);
void f(unsigned char *p, unsigned long n) { fill(p, n); }
```

```click
verifying "parts.c";

extern void fill(uint8* p, uint64 n) {
    owns p[0..n];
    views p[n - 1u64..n + 1u64];
}

void f(uint8* p, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns p[0..n + 1u64];
} by {
    have n - 1u64 <= n + 1u64 by close();
    step();
}
```

```expect
fail: A required resource overlaps a live borrow
```
