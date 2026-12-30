# A loop may copy initialized bytes over initialized ones

The accepted counterpart of
`a_loop_cannot_copy_unwritten_bytes_over_initialized_ones_unnoticed.md`: the
function writes all of `y` before the loop copies it.

```c filename=a_loop_may_copy_initialized_bytes_over_initialized_ones.c
#include <string.h>

int32 f() {
    int32 x[2];
    int32 y[2];
    int32 i;
    x[0] = 1;
    x[1] = 1;
    y[0] = 2;
    y[1] = 3;
    i = 0;
    while (i < 2) {
        memcpy(x, y, 8);
        i = i + 1;
    }
    if (x[1] > 0) {
        return 1;
    }
    return 0;
}
```

```click
import click::bytes;

verifying "a_loop_may_copy_initialized_bytes_over_initialized_ones.c";

int32 f() {
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant i >= 0 and i <= 2;
        invariant defined(y[0]) and defined(y[1]);
        decreases 2 - i;
        maintain by {
            apply(bytes::decode_signed(&y[0]));
            apply(bytes::decode_signed(&y[1]));
            have defined(y[0]) by { close(); }
            have defined(y[1]) by { close(); }
            step();
            have separate(statement(8).statement(0).footprint, memory(y[0])) by { close(); }
            have separate(statement(8).statement(0).footprint, memory(y[1])) by { close(); }
            apply(bytes::representation_part(x as (uint8*), at(call(memcpy, 0).entry, y as (uint8*)), 8u64, 4u64, 4u64));
            apply(bytes::representation_part(x as (uint8*), at(call(memcpy, 0).entry, y as (uint8*)), 8u64, 0u64, 4u64));
            apply(bytes::decode_signed(&x[0]));
            apply(bytes::decode_signed(&x[1]));
            have defined(x[0]) by { close(); }
            have defined(x[1]) by { close(); }
            have defined(y[0]) by { close(); }
            have defined(y[1]) by { close(); }
            step();
        }
    }
}
```

```expect
pass
```
