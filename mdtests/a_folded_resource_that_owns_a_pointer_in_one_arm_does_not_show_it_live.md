# A folded resource that owns a pointer in one arm does not show it live

When `shape` is `A`, `slot(q, p)` owns only `*p`, and `q` may be stale.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(int *q, int *p) {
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

spec enum Shape { A, B }

resource slot(q: int32*, p: int32*) {
    field shape: Shape;
    match shape {
        Shape::A => { owns *p; },
        Shape::B => { owns *p; owns *q; },
    }
}

int32 f(int32* q, int32* p) {
    owns s: slot(q, p);
    ensures result == 0 or result == 1;
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
