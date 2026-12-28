# An integer of a new block read at an unknown index is not compared with a stale pointer's

`u[k]` is the new block's integer when `k` is 0.
`integers_apart_from_a_stored_one_of_a_new_block_are_compared.md` is the control.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(uintptr_t *u, int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    u[0] = (uintptr_t)n;
    int d = u[k] == (uintptr_t)q;
    free(n);
    return d;
}
```

```click
verifying "t.c";

int32 f(uint64* u, int32* q, int32 k) {
    owns u[0..4];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
