# A pointer to the end of a freed block is not usable

`s` is one past the end of the block at `p`, by the contract of `id`. The free
ends the lifetime of that block, so the value of `s` is indeterminate after it,
as the value of `p` is.

```c filename=t.c
#include <stdlib.h>
int *id(int *x);
int f(int *p) {
    int *s = id(p + 1);
    free(p);
    return s == 0;
}
```

```click
verifying "t.c";
extern int32* id(int32* x) {
    ensures result == x;
}
int32 f(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 <= result;
}
```

```expect
fail: use of a pointer into a freed allocation
```
