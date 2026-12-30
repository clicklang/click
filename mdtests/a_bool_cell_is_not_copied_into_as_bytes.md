# A `bool` copied into as bytes may not be read

A `bool` object's byte is 1 or 0. `memcpy` may put any byte in it, and reading
the object then needs that byte to be 0 or 1.

```c filename=bool_memcpy.c
#include <stdbool.h>
#include <string.h>

bool copied(void) {
    bool b = false;
    unsigned char x = 2;
    memcpy(&b, &x, 1);
    return b;
}
```

```click
import click::bytes;

verifying "bool_memcpy.c";

Bool copied() {
    ensures result;
} by {
    step_until(call(memcpy, 0).entry);
    have defined((&x)[0]) by { close(); }
    step();
    apply(bytes::copied_byte(((&b) as Pointer) as (uint8*), at(call(memcpy, 0).entry, &x), 1u64, 0u64));
    have defined((((&b) as Pointer) as (uint8*))[0]) by { close(); }
    step();
    close();
}
```

```expect
fail: read of a `_Bool` whose byte may not be 0 or 1
```
