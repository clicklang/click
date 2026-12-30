# An allocation whose type is unknown is refused

No pointer type says what the block holds.

```c filename=untyped.c
#include <stdlib.h>
int f(void) {
    if (malloc(4)) return 1;
    return 0;
}
```

```click
verifying "untyped.c";

int32 f() {
    ensures result == 0 or result == 1;
}
```

```expect
fail: the type of this allocation is unknown; assign the result of `malloc` to a pointer, or cast it to its pointer type
```
