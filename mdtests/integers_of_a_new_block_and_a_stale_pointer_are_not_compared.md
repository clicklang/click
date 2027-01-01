# Integers of a new block and a pointer that may be stale are not compared

The casts do not change what GCC knows of the two pointers. The control is
`integers_of_a_new_block_and_a_live_or_null_pointer_are_compared.md`.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(int *q) {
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

int32 f(int32* q) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
