# Taking a borrowed pointer cannot grant ownership

Returning the old address does not grant the right to free it.

```c filename=slot.c
#include <stdlib.h>

int *take_borrowed(int **s) {
    int *p = *s;
    *s = 0;
    return p;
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

int32* take_borrowed(int32** s) {
    owns *s;
    requires *s != 0;
    views buffer<int32>(*s);
    produces buffer<int32>(result);
    ensures result == old(*s);
    ensures *s == 0;
}
```

```expect
fail: missing resource fact `owns buffer<int32>(old(s[0]))`
```
