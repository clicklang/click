# An owned slot releases its allocation once

The first free consumes the allocation. The local pointer still has the same bits.

```c filename=slot.c
#include <stdlib.h>

void destroy_owned(int **s) {
    int *p = *s;
    *s = 0;
    free(p);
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

void destroy_owned(int32** s) {
    owns *s;
    requires *s != 0;
    consumes buffer<int32>(*s);
    ensures *s == 0;
} by {
    unfold(buffer<int32>(*s));
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot free an allocation whose lifetime has already ended
```
