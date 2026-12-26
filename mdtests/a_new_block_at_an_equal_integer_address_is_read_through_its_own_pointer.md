# A new block at an equal integer address is read through its own pointer

The control for `a_reused_blocks_contents_are_not_a_freed_pointers.md`: the
address is kept as an integer before the free, so the comparison is defined. `r`
is what `put` stored if the addresses are equal, and 0 otherwise.

```c filename=reused_address.c
#include <stdint.h>
#include <stdlib.h>
int same(uintptr_t p, int *q) { return 0; }
int put(int *q) { *q = 5; return 0; }
int f(int *old) {
    uintptr_t kept = (uintptr_t)old;
    free(old);
    int *q = malloc(4);
    if (q == 0) { return 0; }
    *q = 2;
    int r = 0;
    if (kept == (uintptr_t)q) {
        same(kept, q);
        put(q);
        same(kept, q);
        r = *q;
    }
    free(q);
    return r;
}
```

```click
verifying "reused_address.c";
int32 same(uint64 p, int32 *q) {
    views q[0..1];
    requires p == address(q);
}
int32 put(int32 *q) { owns q[0..1]; ensures q[0] == 5; }
int32 f(int32 *old) {
    consumes old[0..1];
    consumes allocation(old, 4);
    ensures result == 0 or result == 5;
}
```

```expect
pass
```
