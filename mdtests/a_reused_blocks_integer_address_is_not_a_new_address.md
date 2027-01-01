# A reused block's integer address is not a new address

An integer address outlives its block. `malloc` may give the second block the
storage `free` returned, so the two saved words can be equal. gcc and clang
both may still answer the comparison from the blocks the words came from, so it
is refused. Previously the distinct blocks decided the words unequal, and
`reuse` proved `result == 0`.

```c filename=a_reused_blocks_integer_address_is_not_a_new_address.c
#include <stdint.h>
#include <stdlib.h>
int reuse(void) {
    int *p = malloc(16);
    if (!p) return 0;
    uintptr_t x = (uintptr_t)p;
    free(p);
    int *q = malloc(16);
    if (!q) return 0;
    uintptr_t y = (uintptr_t)q;
    free(q);
    if (x == y) return 7;
    return 0;
}
```

```click
verifying "a_reused_blocks_integer_address_is_not_a_new_address.c";

int32 reuse() {
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
