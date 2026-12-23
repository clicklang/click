# Separation from part of a `calloc` allocation does not keep its zeros

`other` promises only that `*q` is apart from `p[0]`, so `put(q)` may write `p[1]`.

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
    ensures separate(memory(*result), memory(p[0..1]));
}
void put(int32* a) { owns *a; ensures *a == 7; }
int32 f() { ensures result == 0; }
```

```expect
fail: unclosed goal
```
