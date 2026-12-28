# A live object past a freed block is usable under another name

`x` is the end of the freed block, and `f` holds the object there as `a`.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *a) {
    free(x - 1);
    return x == 0;
}
```

```click
verifying "t.c";

int32 f(int32* x, int32* a) {
    requires a == x;
    consumes (x - 1)[0..1];
    consumes allocation(x - 1, 4);
    owns a[0..1];
    ensures 0 == 0;
}
```

```expect
pass
```
