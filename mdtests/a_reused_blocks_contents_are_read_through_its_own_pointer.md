# A new block at a freed address is read through its own pointer

The control for `a_reused_blocks_contents_are_not_a_freed_pointers.md`: the same
C, with `same` claiming nothing about the memory, proves what the program returns.

```c filename=reused_block.c
#include <stdlib.h>
int same(int *p, int *q) { return 0; }
int put(int *q) { *q = 5; return 0; }
int f(int *old) {
    int *q = malloc(4);
    if (q == 0) { return 0; }
    *q = 2;
    int r = 0;
    if (old == q) {
        same(old, q);
        put(q);
        same(old, q);
        r = *q;
    }
    free(q);
    return r;
}
```

```click
verifying "reused_block.c";
int32 same(int32 *p, int32 *q) {
    views q[0..1];
    requires address(p) == address(q);
}
int32 put(int32 *q) { owns q[0..1]; ensures q[0] == 5; }
int32 f(int32 *old) { ensures result == 0 or result == 5; }
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
