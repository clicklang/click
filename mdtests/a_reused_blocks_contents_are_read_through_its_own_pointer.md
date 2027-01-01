# A new block is not compared with an unknown pointer before it is used

The program uses the new block only through its own pointer `q`, and GCC and Clang can
still decide `old == q` from the blocks. The twin is
`a_reused_blocks_contents_are_not_a_freed_pointers.md`.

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
fail: a pointer comparison requires both pointers to be live, or one to be null
```
