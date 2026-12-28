# Known index bounds keep a wide-index distance in range

With 64-bit indices the byte distance need not fit `ptrdiff_t`. The stated
bounds settle it, and the held range settles that `p` is not null, so the
subtraction owes nothing.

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
    ensures defined(result);
}
```

```expect
pass
```
