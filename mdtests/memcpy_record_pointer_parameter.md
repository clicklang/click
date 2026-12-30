# Copy a pointer to a record with memcpy

Copying the complete pointer preserves the identity and bounds of the node.
The key follows an eight-byte member, so this read needs the record layout.
Overwriting a parameter through its address also changes what a subsequent
read of that parameter sees.

```c filename=copy.c
#include <string.h>
struct node { long stamp; int key; };

int copied_key(struct node *p) {
    struct node *copy;
    memcpy(&copy, &p, sizeof(copy));
    return copy->key;
}

int replaced_key(struct node *p, struct node *next) {
    memcpy(&p, &next, sizeof(p));
    return p->key;
}
```

```click
verifying "copy.c";

int32 copied_key(struct node *p) {
    views p->key;
    ensures result == p->key;
}

int32 replaced_key(struct node *p, struct node *next) {
    views next->key;
    ensures result == next->key;
}
```

```expect
pass
```
