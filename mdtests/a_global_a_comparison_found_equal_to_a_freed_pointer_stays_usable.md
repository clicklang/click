# A global a comparison found equal to a freed pointer stays usable

`free(p)` ends the block at `p`, never the array `gs`. No path has the two at
one address, and `f` need not hold `gs` to use its address on the path that
assumes it.

```c filename=t.c
#include <stdlib.h>
static int gs[4];
int f(int *p) {
    int *e = gs + 4;
    if (gs == p) {
        free(p);
        return gs == 0;
    }
    if (e == p) {
        free(p);
        return e == 0;
    }
    free(p);
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32* p) {
    requires p != 0;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 <= result;
}
```

```expect
pass
```
