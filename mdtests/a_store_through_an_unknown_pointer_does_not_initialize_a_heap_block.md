# a store through an unknown pointer does not initialize a heap block

Nothing writes the block `malloc` returned, so reading it is undefined. The
store through `q` is at the same offset of another block.

```c filename=t.c
#include <stdlib.h>
int *any(void);
void drop(int *a);

int t(void) {
    int *b = malloc(sizeof(int));
    if (b == 0) {
        return 0;
    }
    int *q = any();
    *q = 5;
    int r = *b;
    drop(q);
    free(b);
    return r == r;
}
```

```click
verifying "t.c";

extern int32 *any() {
    produces *result;
}

extern void drop(int32 *a) {
    consumes *a;
}

int32 t() {
    ensures 0 <= result;
}
```

```expect
fail: read of uninitialized storage
```
