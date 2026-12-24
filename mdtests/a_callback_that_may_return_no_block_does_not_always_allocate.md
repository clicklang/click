# A callback that may return no block does not always allocate

`Alloc` always returns a block, so `use` reads it without a null check. `make`
returns one only when `malloc` succeeds, so it does not satisfy `Alloc`.

```c filename=alloc.c
#include <stdlib.h>
int32 *make(int32 *h) { int32 *p = malloc(4); if (p != 0) { *p = 1; } return p; }
int32 use(int32 *(*f)(int32 *), int32 *h) { int32 *q = f(h); int32 r = *q; free(q); return r; }
int32 top(int32 *h) { return use(&make, h); }
```

```click
verifying "alloc.c";

contract int32* Alloc(int32* h) {
    allocates(result, 4);
    produces result[0..1];
}
int32* make(int32* h) {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
int32 use(int32* (*f)(int32*), int32* h) {
    requires Alloc(f);
    ensures result == result;
}
int32 top(int32* h) {
    ensures result == result;
}
```

```expect
fail: function `make` does not satisfy named contract `Alloc` automatically
```
