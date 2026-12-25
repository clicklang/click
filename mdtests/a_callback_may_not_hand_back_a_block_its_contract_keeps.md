# A callback may not hand back a block its contract keeps

`Taker` keeps the block, so `use` and `top` no longer own it. `peek` returns it
instead of freeing it, and nobody would free it.

```c filename=example.c
#include <stdlib.h>
int32 peek(int32 *o) { return 0; }
int32 use(int32 (*f)(int32 *), int32 *o) { return f(o); }
int32 top(void) {
    int32 *p = malloc(4);
    if (p == 0) { return 0; }
    return use(&peek, p);
}
```

```click
verifying "example.c";

contract int32 Taker(int32* o) {
    consumes allocation(o, 4);
    consumes uninitialized(o[0..1]);
}
int32 peek(int32* o) {
    owns allocation(o, 4);
    owns uninitialized(o[0..1]);
}
int32 use(int32 (*f)(int32*), int32* o) {
    requires Taker(f);
    consumes allocation(o, 4);
    consumes uninitialized(o[0..1]);
    ensures result == result;
}
int32 top() {
    ensures result == result;
}
```

```expect
fail: function `peek` does not satisfy named contract `Taker` automatically
```
