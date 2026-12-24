# `memset` of zero bytes needs a non-null destination

GCC at `-O2` returns 2 here for a null `p`; see
`mdtests/memcpy_of_no_bytes_needs_a_destination.md`.

```c filename=null.c
#include <string.h>
int clear(unsigned char *p, unsigned long n) {
    memset(p, 0, n);
    if (p == 0) return 1;
    return 2;
}
```

```click
verifying "null.c";

int32 clear(uint8* p, uint64 n) {
    requires p == 0;
    requires n == 0u64;
    ensures result == 1;
}
```

```expect
fail: unproved obligation: `n == 0u64 implies p != 0`
```
