# A field is not converted to an integer beside a new block

Nothing is freed here, but the caller may have left a freed pointer in
`b->p`, and `n` may have its address.

```c filename=convert.c
#include <stdint.h>
#include <stdlib.h>
struct box { int *p; };
int tag(struct box *b) {
    int *n = malloc(4);
    if (n == 0) { return 0; }
    int r = ((uintptr_t)b->p & 3) == 0;
    free(n);
    return r;
}
```

```click
verifying "convert.c";

int32 tag(struct box* b) {
    views b->p;
    ensures result == 0 or result == 1;
}
```

```expect
fail: conversion to an integer of a pointer that is not shown to point to a live object
```
