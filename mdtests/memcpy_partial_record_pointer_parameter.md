# A partial memcpy leaves the pointer uninitialized

Three bytes do not establish the copied pointer, even when the source
pointer is known to designate a readable field.

```c filename=copy.c
#include <string.h>
struct node { long stamp; int key; };

int copied_key(struct node *p) {
    struct node *copy;
    memcpy(&copy, &p, 3);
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
fail: missing resource fact `views copy[0..1]`
```
