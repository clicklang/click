# `memcpy` of zero bytes needs a non-null destination

C requires valid pointers even when the count is zero (C11 7.24.1p2). GCC at
`-O2` relies on it: after the call it takes `p` to be non-null, deletes the test
and returns 2 for a null `p`.

```c filename=null.c
#include <string.h>
int copy(unsigned char *p, const unsigned char *q, unsigned long n) {
    memcpy(p, q, n);
    if (p == 0) return 1;
    return 2;
}
```

```click
verifying "null.c";

int32 copy(uint8* p, const uint8* q, uint64 n) {
    requires p == 0;
    requires q != 0;
    requires n == 0u64;
    ensures result == 1;
}
```

```expect
fail: unproved obligation: `n == 0u64 implies p != 0`
```
