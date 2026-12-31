# A pass that continues before it clears a struct may leave padding unwritten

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
        *at = from;
        if (i == c) {
            i = i + 1;
            continue;
        }
        memset(at, 0, sizeof(struct item));
        i = i + 1;
    }
    return bytes[12];
}
```

The `continue` skips the `memset` that would write byte 12 again.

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
