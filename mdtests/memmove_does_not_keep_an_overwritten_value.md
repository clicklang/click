# memmove does not keep an overwritten value

```c filename=move.c
#include <string.h>
int f(void) {
    int a[2];
    a[0] = 1; a[1] = 2;
    memmove(a, a + 1, 4);
    return a[0];
}
```

```click
verifying "move.c";

int32 f() {
    ensures result == 1;
} by {
    step_until(statement(3).entry);
    step(memmove, { before: 0u64, after: 4u64 });
}
```

```expect
fail: left side evaluated to 2, right side evaluated to 1
```
