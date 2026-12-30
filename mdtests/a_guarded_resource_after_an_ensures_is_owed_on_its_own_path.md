# A guarded resource after an `ensures` is owed on its own path

`f` frees `p` whatever it returns, so it cannot return `p[0..1]` when the result
is zero. The `ensures` written before the two guarded clauses does not move
the guards to other clauses.

```c filename=owed.c
#include <stdlib.h>
int f(int *p, int *q, int m) {
    free(p);
    if (m > 3) return 0;
    return -1;
}
```

```click
verifying "owed.c";

int32 f(int32 *p, int32 *q, int32 m) {
    requires p != 0;
    consumes allocation(p, 4);
    consumes p[0..1];
    consumes *q;
    ensures result == 0 or result == -1;
    if result == 0 { produces p[0..1]; }
    if result != 0 { produces *q; }
}
```

```expect
fail: must return `owns p[0..1]`
```
