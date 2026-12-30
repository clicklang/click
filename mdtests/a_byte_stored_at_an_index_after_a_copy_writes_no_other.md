# A byte stored at an index after a copy writes no other

```c filename=heap.c
#include <stdlib.h>
#include <string.h>
struct item { int *p; int k; };

int f(struct item *from, int at)
{
    struct item *item = malloc(sizeof(struct item));
    if (item == 0)
        return 0;
    unsigned char *bytes = (void *)item;
    int s;
    memset(item, 0, sizeof(struct item));
    memcpy(item, from, sizeof(struct item));
    bytes[at] = 1;
    s = bytes[12];
    free(item);
    return s;
}
```

The store may have reached another byte than the padding byte read here.

```click
verifying "heap.c";

int32 f(struct item* from, int32 at) {
    views *from;
    requires 0 <= at and at < 16;
} by {
    step();
    step();
    if item == 0 {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
fail:read of uninitialized storage
```
