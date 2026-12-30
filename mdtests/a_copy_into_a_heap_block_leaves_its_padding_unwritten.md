# A copy into a heap block leaves its padding unwritten

```c filename=heap.c
#include <stdlib.h>
#include <string.h>
struct item { int *p; int k; };

int f(struct item *from)
{
    struct item *item = malloc(sizeof(struct item));
    if (item == 0)
        return 0;
    unsigned char *bytes = (void *)item;
    int s;
    memset(item, 0, sizeof(struct item));
    memcpy(item, from, sizeof(struct item));
    s = bytes[12];
    free(item);
    return s;
}
```

`views *from` promises the fields and not the padding, so the copy may put
unwritten bytes over the ones `memset` wrote.

```click
verifying "heap.c";

int32 f(struct item* from) {
    views *from;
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
