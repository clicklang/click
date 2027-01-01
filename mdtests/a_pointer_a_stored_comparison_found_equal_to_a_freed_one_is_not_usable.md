# a pointer a stored comparison found equal to a freed one is not usable

`same` keeps the result of the comparison. Testing it after `free(p)` still says
that `q` is the freed pointer.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    int same = q == p;
    free(p);
    if (!same) return 0;
    return q == 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p != 0;
    ensures 0 == 0;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
