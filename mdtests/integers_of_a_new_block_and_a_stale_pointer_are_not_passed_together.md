# Integers of a new block and a pointer that may be stale are not passed together

`same` compares two integers and cannot see where they came from, so the call is
refused.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int same(uintptr_t a, uintptr_t b) { return a == b; }
int f(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = same((uintptr_t)q, (uintptr_t)n);
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 same(uint64 a, uint64 b) {
    ensures result == 0 or result == 1;
}

int32 f(int32* q) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
