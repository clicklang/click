# A pointer kept from a free is not converted to an integer

`q` may be a copy of `p`. Its value is then indeterminate after `free(p)`, and
so is the integer. The control is
`a_pointer_converted_before_the_free_keeps_its_integer.md`.

```c filename=convert.c
#include <stdint.h>
#include <stdlib.h>
int tag(int *p, int *q) {
    free(p);
    return ((uintptr_t)q & 3) == 0;
}
```

```click
verifying "convert.c";

int32 tag(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
}
```

```expect
fail: conversion to an integer of a pointer that is not shown to point to a live object
```
