# A struct one exit of a loop lent keeps its padding unwritten

```c filename=lend.c
#include <string.h>
struct item { int *p; int k; };
void update(struct item *item);

int f(struct item *a, int n)
{
    unsigned char *bytes = (void *)a;
    memset(a, 0, sizeof(struct item));
    struct item *at = a;
    while (n > 0) {
        update(at);
        if (at->k)
            break;
        at = a;
        n = n - 1;
    }
    return bytes[12];
}
```

The `break` leaves after `update`, which may assign the whole struct and so
leave its padding unwritten. The read after the loop may see that.

```click
extern void update(struct item* item) { owns *item; }

verifying "lend.c";

int32 f(struct item* a, int32 n) {
    owns *a;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n;
        owns *a;
        invariant at == a;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
