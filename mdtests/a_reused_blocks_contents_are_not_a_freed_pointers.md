# A new block at a freed address is not read through the freed pointer

`old` may hold the address of a block freed earlier, which `malloc` returns
again as `q`. The C comparison is then true, but only of the addresses. If
`same` proved `p[0] == q[0]` from equal addresses, the caller could carry
`old[0] == 2` across `put`, which writes only `q`, and conclude that `q[0]` is
both 2 and 5. The program returns 5.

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
    ensures p[0] == q[0];
}
int32 put(int32 *q) { owns q[0..1]; ensures q[0] == 5; }
int32 f(int32 *old) { ensures result == 0; }
```

```expect
fail: ensures p[0] == q[0]
```
