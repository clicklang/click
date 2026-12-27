# A resource checks the type of its payload pointer

An integer pointer cannot satisfy the contract for a wider element.

```c filename=slot.c
#include <stdlib.h>

void clear(int **s) { *s = 0; }
```

```click
verifying "slot.c";

resource buffer<T>(p: T*) {
    if p != 0 {
        owns allocation(p, sizeof(T));
        owns *p;
    }
}

void clear(int32** s) {
    owns *s;
    consumes buffer<uint64>(*s);
    ensures *s == 0;
}
```

```expect
fail: expects uint64*, got int32*
```
