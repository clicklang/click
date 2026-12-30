# An allocation stored in a member is checked by a later test

The field holds the undecided block until a test of the field, or of the local
it was copied from, decides it.

```c filename=later.c
#include <stdlib.h>
struct box { char *p; };
int by_field(struct box *b) {
    char *t = malloc(16);
    b->p = t;
    if (!b->p) return 0;
    b->p[0] = 7;
    int r = b->p[0];
    free(b->p);
    b->p = 0;
    return r - 7;
}
int by_local(struct box *b) {
    char *t = malloc(16);
    b->p = t;
    if (!t) return 0;
    b->p[0] = 7;
    int r = b->p[0];
    free(b->p);
    b->p = 0;
    return r - 7;
}
```

```click
verifying "later.c";

int32 by_field(struct box* b) {
    owns b->p;
    ensures result == 0;
}

int32 by_local(struct box* b) {
    owns b->p;
    ensures result == 0;
}
```

```expect
pass
```
