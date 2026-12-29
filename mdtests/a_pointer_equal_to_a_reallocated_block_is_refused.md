# A pointer equal to a reallocated block is refused

`r` equals `p`. When `realloc` succeeds it ends the old block, so comparing `r` is refused although only `p` was passed to `realloc`.

```c filename=a_pointer_equal_to_a_reallocated_block_is_refused.c
#include <stdlib.h>

int *id(int *x) { return x; }

int f(void) {
    int *p = malloc(4);
    if (p == 0) {
        return 0;
    }
    *p = 1;
    int *r = id(p);
    int *q = realloc(p, 8);
    if (q == 0) {
        free(p);
        return 0;
    }
    int x = 0;
    if (r == 0) {
        x = 1;
    }
    free(q);
    return x;
}
```

```click
verifying "a_pointer_equal_to_a_reallocated_block_is_refused.c";

int32* id(int32* x) {
    ensures result == x;
}

int32 f() {
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation: its value is indeterminate after the free
  operation: `r == 0`
```
