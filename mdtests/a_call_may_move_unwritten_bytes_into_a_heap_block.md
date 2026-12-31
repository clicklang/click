# A call may move unwritten bytes into a heap block

```c filename=heap.c
#include <stdlib.h>
#include <string.h>
struct item { int *p; int k; };
void move_bytes(unsigned char *to, unsigned char *from);
int f(struct item *from)
{
    struct item *item = malloc(sizeof(struct item));
    if (item == 0)
        return 0;
    unsigned char *bytes = (void *)item;
    int s;
    memset(item, 0, sizeof(struct item));
    unsigned char other[16];
    move_bytes(bytes, other);
    s = bytes[8];
    free(item);
    return s;
}
```

`move_bytes` may put the unwritten bytes of `other` over the ones `memset`
wrote.

```click
extern void move_bytes(uint8* to, uint8* from) {
    owns uninitialized(to[0..16]);
    views uninitialized(from[0..16]);
    requires separate(memory(to[0..16]), memory(from[0..16]));
}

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
