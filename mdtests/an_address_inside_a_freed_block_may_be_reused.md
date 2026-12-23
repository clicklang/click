# An address inside a freed block may be reused

The second `malloc` may return the first block again.

```c filename=an_address_inside_a_freed_block_may_be_reused.c
#include <stdlib.h>

int f(void) {
    int *p = malloc(8);
    if (p == 0) return 0;
    unsigned long before = (unsigned long)(p + 1);
    free(p);
    int *q = malloc(8);
    if (q == 0) return 0;
    int same = before == (unsigned long)(q + 1);
    free(q);
    return same;
}
```

```click
verifying "an_address_inside_a_freed_block_may_be_reused.c";

int32 f() { ensures result == 0; }
```

```expect
fail: result == 0
```
