# A representation copy cannot change a record pointer target

The bytes of a `struct node *` do not make a `struct other *`: a snapshot decodes
only at the type it was taken of, so the copied pointer is not shown to be
`defined`.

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
import click::bytes;

verifying "copy.c";

int32 copied_key(struct node *p) {
    views p->key;
    ensures result == p->key;
} by {
    apply(bytes::decode_pointer(&p));
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::decode_pointer(&copy));
    have defined((&copy)[0]) by { close(); }
    step();
    close();
}
```

```expect
fail: could not establish `defined((&copy)[0])`
```
