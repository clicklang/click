# A resource held zero times does not show its pointer live

`f` holds `k` of `whole(q)`, and `k` may be 0, so nothing shows that `q` points
to a live object.

```c filename=t.c
#include <stdlib.h>
int f(int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource whole(q: int32*) { owns allocation(q, 4); }

int32 f(int32* q, int32 k) {
    requires k >= 0;
    owns k of whole(q);
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
