# a pointer a comparison found apart from a freed one stays usable

Where the test found `q` apart from `p`, `free(p)` leaves `q` usable.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    if (q == p) {
        free(p);
        return 7;
    }
    free(p);
    return q == 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires q == p or address(q) != address(p);
    ensures 0 <= result;
}
```

```expect
pass
```
