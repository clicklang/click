# An integer written over whole is not of the new block

`memset` writes all eight bytes that `n`'s pointer left in `bytes`, so `b`
is not made from it.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q) {
    int *n = make();
    unsigned char bytes[8];
    memcpy(bytes, &n, 8);
    memset(bytes, 0, 8);
    uintptr_t b;
    memcpy(&b, bytes, 8);
    int same = b == (uintptr_t)q;
    free(n);
    return same;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32* q) {
    ensures 0 == 0;
}
```

```expect
pass
```
