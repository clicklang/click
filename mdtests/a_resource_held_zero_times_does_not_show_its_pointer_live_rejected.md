# A resource held zero times does not show its pointer live

`cell(q)` held zero times says nothing about `q`, which may point into a freed
block. The control is `a_resource_held_at_least_once_shows_its_pointer_live.md`.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int same(int *q, int count) {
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
resource cell(p: int32*) {
    owns *p;
}
int32 same(int32* q, int32 count) {
    requires 0 <= count;
    owns count of cell(q);
    ensures result == 0 or result == 1;
}
```

```expect
fail: use together of integers made from two pointers that are not both shown to point to live objects
```
