# a live pointer a comparison found at the end of a freed block stays usable

Two objects can sit side by side, so a held `q` and a static `table` stay usable
when a test, stored or not, finds them at the end of `*p`.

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
pass
```
