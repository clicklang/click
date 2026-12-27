# A pointer to a live object is converted to an integer after a free

What allows the conversion once a block was freed: a view of the object, which
also covers the end of an array, a null pointer, and a block of the function's
own.

```c filename=convert.c
#include <stdint.h>
#include <stdlib.h>
int end(int *p, int *a) {
    free(p);
    return ((uintptr_t)(a + 4) & 3) == 0;
}
int null(int *p, int *a) {
    free(p);
    return ((uintptr_t)a & 3) == 0;
}
int own(int *p) {
    free(p);
    int *n = malloc(4);
    int r = ((uintptr_t)n & 3) == 0;
    if (n != 0) { free(n); }
    return r;
}
```

```click
verifying "convert.c";

int32 end(int32* p, int32* a) {
    consumes p[0..1];
    consumes allocation(p, 4);
    views a[0..4];
    ensures result == 0 or result == 1;
}

int32 null(int32* p, int32* a) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires a == 0;
    ensures result == 0 or result == 1;
}

int32 own(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
