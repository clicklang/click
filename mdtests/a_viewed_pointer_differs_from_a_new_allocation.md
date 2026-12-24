# A viewed pointer differs from a new allocation

`views old[0..1]` says `old` points to live memory, so a new allocation and a
local are other objects at other addresses.

```c filename=a_viewed_pointer_differs_from_a_new_allocation.c
#include <stdlib.h>
#include <stdint.h>

int same(int *old) {
    int c[2];
    c[0] = 1;
    int *q = malloc(16);
    if (q == 0) return 0;
    int r = 0;
    if (old == q) r = 7;
    if (old == c) r = 8;
    if ((uintptr_t)old == (uintptr_t)(c + 1)) r = 9;
    free(q);
    return r;
}
```

```click
verifying "a_viewed_pointer_differs_from_a_new_allocation.c";

int32 same(int32* old) {
    views old[0..1];
    ensures result == 0;
}
```

```expect
pass
```
