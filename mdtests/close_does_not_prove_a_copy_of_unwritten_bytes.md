# `close()` does not prove a copy of unwritten bytes defined

`a.value` was never written, so following the copy back to it proves nothing
about `b.value`.

```c filename=t.c
#include <string.h>
struct S { char tag; int value; };
int f(void) {
    struct S a;
    struct S b;
    a.tag = 1;
    memcpy(&b, &a, sizeof(struct S));
    return b.value;
}
```

```click
verifying "t.c";
int32 f() {
    ensures true;
}
```

```expect
fail: read of uninitialized storage
```
