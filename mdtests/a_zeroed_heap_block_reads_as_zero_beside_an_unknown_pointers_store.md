# a zeroed heap block reads as zero beside an unknown pointer's store

The initialized twin of
[`a_store_through_an_unknown_pointer_does_not_initialize_a_heap_block.md`](a_store_through_an_unknown_pointer_does_not_initialize_a_heap_block.md):
the two owned blocks are separate, so the store through `q` leaves the zero.

```c filename=t.c
#include <stdlib.h>
int *any(void);
void drop(int *a);

int t(void) {
    int *b = calloc(1, sizeof(int));
    if (b == 0) {
        return 0;
    }
    int *q = any();
    *q = 5;
    int r = *b;
    drop(q);
    free(b);
    return r;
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
    ensures result == 0;
}
```

```expect
pass
```
