# Inserting a pointer cannot duplicate ownership

Storing the pointer transfers the caller's permission. Returning the original permission as well would duplicate it.

```c filename=slot.c
#include <stdlib.h>

void insert_owned(int **s, int *p) { *s = p; }
```

```click
verifying "slot.c";

resource buffer<T>(p: T*) {
    if p != 0 {
        owns allocation(p, sizeof(T));
        owns *p;
    }
}

void insert_owned(int32** s, int32* p) {
    owns *s;
    requires *s == 0;
    requires p != 0;
    consumes buffer<int32>(p);
    produces buffer<int32>(*s);
    produces buffer<int32>(old(p));
    ensures *s == p;
}
```

```expect
fail: must return `buffer<int32>(old(p))`
```
