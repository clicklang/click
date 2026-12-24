# A held range shows a wide-index distance is not from null

With 64-bit indices the subtraction owes that its byte distance fits
`ptrdiff_t`. The bounds show that, and the held range already shows that `p`
is not null, so no requirement states it.

```c filename=t.c
#include <stddef.h>
long viewed(int *p, long i, long j) { return &p[i] - &p[j]; }
long owned(int *p, size_t i, size_t j) { return &p[i] - &p[j]; }
```

```click
verifying "t.c";

int64 viewed(int32* p, int64 i, int64 j) {
    requires 0i64 <= i and i < 100i64 and 0i64 <= j and j < 100i64;
    views p[0..100];
    ensures result == i - j;
}

int64 owned(int32* p, uint64 i, uint64 j) {
    requires i < 100u64 and j < 100u64;
    owns p[0..100];
    ensures result == (i as int64) - (j as int64);
}
```

```expect
pass
```
