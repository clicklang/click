# A folded resource that may be empty does not show its pointer live

When `k` is 0, `cell(q, k)` owns nothing, and `q` may be stale.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource cell(q: int32*, k: int32) { if k != 0 { owns q[0..1]; } }

int32 f(int32* q, int32 k) {
    owns cell(q, k);
    ensures result == 0 or result == 1;
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
