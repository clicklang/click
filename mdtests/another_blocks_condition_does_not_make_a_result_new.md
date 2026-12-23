# Another block's condition does not make a result new

`Alloc` returns `o`'s allocation when `n > 0`, and a new block when the result
is nonnull. The first condition holds in `use`, but it says nothing about the
result, so `use` may not assume that `malloc` succeeded.

```c filename=alloc.c
#include <stdlib.h>
int32 *make(int32 n, int32 *o) { int32 *p = malloc(4); if (p != 0) { *p = 1; } return p; }
int32 use(int32 *(*f)(int32, int32 *), int32 *o) {
    int32 *r = f(1, o);
    if (r == 0) { return 1; }
    free(r);
    return 0;
}
int32 top(int32 *o) { return use(&make, o); }
```

```click
verifying "alloc.c";

contract int32* Alloc(int32 n, int32* o) {
    consumes allocation(o, 4);
    if n > 0 {
        produces allocation(o, 4);
    }
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
int32* make(int32 n, int32* o) {
    owns allocation(o, 4);
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
int32 use(int32* (*f)(int32, int32*), int32* o) {
    requires Alloc(f);
    owns allocation(o, 4);
    ensures result == 0;
}
int32 top(int32* o) {
    owns allocation(o, 4);
    ensures result == 0;
}
```

```expect
fail: could not select a conditional resource effect
```
