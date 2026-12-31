# A struct a pointer may have named keeps no padding written

```c filename=pass.c
#include <string.h>
struct item { int *p; int k; };

int f(int n, int c)
{
    struct item one;
    struct item two;
    struct item from;
    struct item *at = &one;
    unsigned char *bytes = (void *)at;
    from.p = 0;
    from.k = 1;
    memset(&one, 0, sizeof(struct item));
    memset(&two, 0, sizeof(struct item));
    int i = 0;
    while (i < n) {
        struct item *to;
        if (i == c) {
            to = &one;
        } else {
            to = &two;
        }
        *to = from;
        i = i + 1;
    }
    return bytes[12];
}
```

`to` may be `&one` in some pass, so byte 12 of `one` may be unwritten.

```click
verifying "pass.c";

int32 f(int32 n, int32 c) {
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
