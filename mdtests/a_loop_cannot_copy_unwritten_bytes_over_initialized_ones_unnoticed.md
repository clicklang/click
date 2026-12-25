# A loop cannot copy unwritten bytes over initialized ones unnoticed

`memcpy` carries the unwritten `y[1]` over `x[1]`. The loop head keeps every byte
initialized at loop entry as initialized, so the branch on `x[1]` after the loop
used to verify although it reads an indeterminate value.

```c filename=a_loop_cannot_copy_unwritten_bytes_over_initialized_ones_unnoticed.c
#include <string.h>

int32 f() {
    int32 x[2];
    int32 y[2];
    int32 i;
    x[0] = 1;
    x[1] = 1;
    y[0] = 2;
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
verifying "a_loop_cannot_copy_unwritten_bytes_over_initialized_ones_unnoticed.c";

int32 f() {
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant i >= 0 and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: the loop body leaves memory uninitialized that may have been initialized at the loop head
```
