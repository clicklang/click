# `memcpy` from an unwritten local leaves an initialized scalar unwritten

`x` held 1 before the copy, and that cannot justify reading it afterwards.
Clang at `-O1` and above returns 0 here.

```c filename=copy.c
#include <string.h>

int answer(void) {
    int x = 1;
    int y;
    memcpy(&x, &y, sizeof(int));
    return (x == 0) + (x != 0);
}
```

```click
verifying "copy.c";

int32 answer() { ensures result == 1; }
```

```expect
fail:read of uninitialized storage
```
