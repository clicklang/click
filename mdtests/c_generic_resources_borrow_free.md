# Clearing a borrowed slot cannot free the payload

A view of the allocation lets the function read the cell. Only the owner can free it.

```c filename=slot.c
#include <stdlib.h>

void destroy_borrowed(int **s) {
    int *p = *s;
    *s = 0;
    free(p);
}
```

```click
verifying "slot.c";

resource buffer<T>(p: T*) {
    if p != 0 {
        owns allocation(p, sizeof(T));
        owns *p;
    }
}

void destroy_borrowed(int32** s) {
    owns *s;
    requires *s != 0;
    views buffer<int32>(*s);
    ensures *s == 0;
} by {
    with(buffer<int32>(*s)) {
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: cannot free a pointer that is not a live heap allocation
```
