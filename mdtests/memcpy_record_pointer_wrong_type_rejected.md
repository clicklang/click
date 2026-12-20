# A representation copy cannot change a record pointer target

The bytes of a `struct node *` do not authorize a `struct other *` view of the node.

```c filename=copy.c
#include <string.h>
struct node { long stamp; int key; };

struct other { long stamp; int key; };
int copied_key(struct node *p) {
    struct other *copy;
    memcpy(&copy, &p, sizeof(copy));
    return copy->key;
}

```

```click
verifying "copy.c";

int32 copied_key(struct node *p) {
    views p->key;
    ensures result == p->key;
}

```

```expect
fail: read of uninitialized storage
```
