# A freed block's address may be reused

`before` is a number taken while the first block was allocated. After `free`,
the next `malloc` may return the same address, as glibc's does here, so the
function can return 1. The two blocks have different identities, and previously
that decided the comparison `0`.

```c filename=a_freed_blocks_address_may_be_reused.c
#include <stdlib.h>

int reused(void) {
    int *first = malloc(4);
    if (first == 0) return 0;
    unsigned long before = (unsigned long)first;
    free(first);
    int *second = malloc(4);
    if (second == 0) return 0;
    int same = before == (unsigned long)second;
    free(second);
    return same;
}
```

```click
verifying "a_freed_blocks_address_may_be_reused.c";

int32 reused() {
    ensures result == 0;
}
```

```expect
fail: `ensures result == 0` failed for
```
