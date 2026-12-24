# `memcmp` of zero bytes needs two non-null pointers

GCC at `-O2` returns 2 here for a null `q`; see
`mdtests/memcpy_of_no_bytes_needs_a_destination.md`.

```c filename=null.c
#include <string.h>
int same(const unsigned char *p, const unsigned char *q, unsigned long n) {
    int order = memcmp(p, q, n);
    if (q == 0) return 1;
    return 2;
}
```

```click
verifying "null.c";

int32 same(const uint8* p, const uint8* q, uint64 n) {
    requires p != 0;
    requires q == 0;
    requires n == 0u64;
    ensures result == 1;
}
```

```expect
fail: unproved obligation: `n == 0u64 implies q != 0`
```
