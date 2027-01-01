# A block is not looked up by an integer of a freed one

`f` keeps the address of `old` as an integer, frees `old`, and tests whether a
new block has that address. The test is refused, even though the program reads
the new block only through its own pointer.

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
fail: a pointer comparison requires both pointers to be live, or one to be null
```
