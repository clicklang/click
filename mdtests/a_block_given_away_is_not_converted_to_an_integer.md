# A block given away is not converted to an integer

`give` may have freed the block or kept it in `full(a)`, so nothing shows that it
is still live.

```c filename=t.c
#include <stdint.h>
struct pool { int *slot; };
void give(struct pool *a, int *p);
int *mk(void);
int f(struct pool *a) {
    int *held = mk();
    give(a, held);
    return ((uintptr_t)held & 3) == 0;
}
```

```click
verifying "t.c";

resource full(a: struct pool*) {
    owns a->slot;
    owns allocation(a->slot, 4);
    owns a->slot[0..1];
}

extern int32* mk() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern void give(struct pool* a, int32* p) {
    consumes a->slot;
    consumes allocation(p, 4);
    consumes p[0..1];
    produces full(a);
}

int32 f(struct pool* a) {
    consumes a->slot;
    produces full(a);
    ensures result == 0 or result == 1;
}
```

```expect
fail: conversion to an integer of a pointer to a block that is not shown to be still live
```
