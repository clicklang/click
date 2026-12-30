# A copy into a local leaves its padding unwritten for a call

```c filename=local.c
#include <string.h>
struct item { int *p; int k; };
int sum(unsigned char *bytes);

int f(struct item *from)
{
    struct item item;
    struct item *at = &item;
    unsigned char *bytes = (void *)at;
    memset(at, 0, sizeof(struct item));
    memcpy(at, from, sizeof(struct item));
    return sum(bytes);
}
```

`views *from` promises the fields and not the padding, so the copy may put
unwritten bytes over the ones `memset` wrote. `sum` reads all sixteen.

```click
extern int32 sum(uint8* bytes) { views bytes[0..16]; }

verifying "local.c";

int32 f(struct item* from) {
    views *from;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail:the caller has not initialized every byte of it
```
