# The end of a block is not compared with a static array

`p + 1` is the end of the block at `p`, which may be the address of `table`. gcc
then decides `table == p + 1` from the objects and not the addresses.

```c filename=t.c
#include <stdlib.h>
static int table[4];
int f(int *p, int *q) {
    int beside = table == p + 1;
    if (q == p + 1) {
        free(p);
        return q == 0;
    }
    free(p);
    if (beside) return table == 0;
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    views q[0..1];
    requires p != 0;
    requires q != 0;
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
