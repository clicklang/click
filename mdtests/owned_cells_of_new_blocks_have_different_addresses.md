# Owned cells of new blocks have different addresses

The size of these blocks is symbolic, so their identity alone does not say they
are nonempty. Each holds an owned first cell, and those are separate.

```c filename=alloc.c
int32 *make(int32 n);
void drop(int32 *p, int32 n);
int32 same(int32 n) {
    int32 *a = make(n);
    int32 *b = make(n);
    int32 r = a == b;
    drop(a, n);
    drop(b, n);
    return r;
}
```

```click
verifying "alloc.c";

extern int32* make(int32 n) {
    requires 0 < n and n < 100;
    allocates(result, n * 4);
    produces result[0..n];
}
extern void drop(int32* p, int32 n) {
    requires 0 < n and n < 100;
    consumes allocation(p, n * 4);
    consumes p[0..n];
}
int32 same(int32 n) {
    requires 0 < n and n < 100;
    ensures result == 0;
} by {
    step(); step(); step(); step(); step(); step();
    have separate(memory(a[0..1]), memory(b[0..1])) by close();
    have a != b by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
