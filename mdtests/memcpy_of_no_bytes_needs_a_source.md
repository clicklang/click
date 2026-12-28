# `memcpy` of zero bytes needs a non-null source

The source of an empty copy must be non-null too. GCC at `-O2` returns 2 here
for a null `q`; see `mdtests/memcpy_of_no_bytes_needs_a_destination.md`.

```c filename=null.c
#include <string.h>
int copy(unsigned char *p, const unsigned char *q, unsigned long n) {
    memcpy(p, q, n);
    if (q == 0) return 1;
    return 2;
}
```

```click
verifying "null.c";

int32 copy(uint8* p, const uint8* q, uint64 n) {
    requires p != 0;
    requires q == 0;
    requires n == 0u64;
    ensures result == 1;
}
```

```expect
fail: unproved obligation: `n == 0u64 implies q != 0`
```
