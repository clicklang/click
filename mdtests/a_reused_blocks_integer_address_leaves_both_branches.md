# A reused block's integer address leaves both branches

The true control of
`a_reused_blocks_integer_address_is_not_a_new_address.md`: the words of a freed
block and a later one may be equal or not, so the function returns one of its
two values. Two pointers into distinct live objects still compare unequal.

```c filename=a_reused_blocks_integer_address_leaves_both_branches.c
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

int live(void) {
    int a[2];
    int b[2];
    if (a == b) return 7;
    return 0;
}
```

```click
verifying "a_reused_blocks_integer_address_leaves_both_branches.c";

int32 reuse() {
    ensures result == 0 or result == 7;
}

int32 live() {
    ensures result == 0;
}
```

```expect
pass
```
