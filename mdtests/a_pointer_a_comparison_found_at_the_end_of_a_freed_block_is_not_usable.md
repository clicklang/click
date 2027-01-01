# a pointer a comparison found at the end of a freed block is not usable

`q` has the address just past `*p`, and nothing says that it points to another
object there.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    if (q == p + 1) {
        free(p);
        return q == 0;
    }
    free(p);
    return 0;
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
fail: a pointer comparison requires both pointers to be live, or one to be null
```
