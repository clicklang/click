# A `_Bool` parameter written by `memset` is refused

The parameter's byte is 2 after the call. GCC returns 2 from `f`.

```c filename=parameter.c
#include <string.h>

int f(_Bool o) {
    memset(&o, 2, 1);
    return o;
}
```

```click
verifying "parameter.c";

int32 f(bool o) {
    ensures result <= 1;
}
```

```expect
fail: undefined behavior: read of a `_Bool` whose byte may not be 0 or 1
```
