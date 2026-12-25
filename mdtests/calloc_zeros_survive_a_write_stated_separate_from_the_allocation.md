# `calloc`'s zeros survive a write stated separate from the allocation

`other` promises that `*q` is apart from all of `p`, so `put(q)` leaves `p[1]` zero.

```c filename=separate.c
#include <stdlib.h>
int *other(int *p);
void put(int *a) { *a = 7; }
int f(void) {
    int *p = calloc(4, 4);
    if (!p) return 0;
    int *q = other(p);
    put(q);
    int r = p[1];
    free(p);
    return r;
}
```

```click
verifying "separate.c";
extern int32* other(int32* p) {
    produces *result;
    ensures separate(memory(*result), memory(p[0..4]));
}
void put(int32* a) { owns *a; ensures *a == 7; }
int32 f() { ensures result == 0; }
```

```expect
pass
```
