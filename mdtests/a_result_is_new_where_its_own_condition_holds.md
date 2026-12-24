# A result is new where its own condition holds

`make` returns a new block when `n > 0`, whatever it does with `o`'s
allocation, so `use` may rely on a nonnull result that is not `o`. The `views`
says `o` points to a live object; a freed `o` could have the new address.

```c filename=alloc.c
#include <stdlib.h>
int32 *make(int32 n, int32 m, int32 *o);
int32 use(int32 *o) {
    int32 *r = make(1, 0, o);
    if (r == 0) { return 1; }
    if (r == o) { return 1; }
    free(r);
    return 0;
}
```

```click
verifying "alloc.c";

extern int32* make(int32 n, int32 m, int32* o) {
    if m > 0 {
        produces allocation(o, 4);
    }
    if n > 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
int32 use(int32* o) {
    views o[0..1];
    ensures result == 0;
}
```

```expect
pass
```
