# memmove moves an unwritten int over a written one

`a[0]` was written, but the call moved the unwritten `a[1]` onto it.

```c filename=move.c
#include <string.h>
int f(void) {
    int a[3];
    a[0] = 1; a[2] = 3;
    memmove(a, a + 1, 8);
    return a[0];
}
```

```click
verifying "move.c";

int32 f() {
    ensures result == result;
} by {
    step_until(statement(3).entry);
    step(memmove, { before: 0u64, after: 4u64 });
}
```

```expect
fail: read of uninitialized storage
```
