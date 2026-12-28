# Integers of a new block and a pointer that may be stale are not subtracted

The difference tells whether the two are equal as a comparison does, here through
locals.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    uintptr_t old = (uintptr_t)q;
    uintptr_t new = (uintptr_t)n + 4;
    uintptr_t apart = new - old;
    free(n);
    return apart == 4;
}
```

```click
verifying "t.c";

int32 f(int32* q) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
