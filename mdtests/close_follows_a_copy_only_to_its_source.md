# `close()` follows a copy only to its source

The copy is written after the call and the source never is. The equality the call
stated was about the copied bytes as they were then, and says nothing about the
source from what is stored in the copy later.

```c filename=t.c
#include <string.h>
struct S { char tag; int value; };
int f(int v) {
    struct S a;
    struct S b;
    a.tag = 1;
    memcpy(&b, &a, sizeof(struct S));
    b.value = v;
    return a.value;
}
```

```click
verifying "t.c";
int32 f(int32 v) {
    ensures true;
}
```

```expect
fail: read of uninitialized storage
```
