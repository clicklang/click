# A new block at a freed address stays usable

`malloc` may return the address `free(p)` gave up. The integers compare equal then, which says nothing about the pointers, so `q` and its copy `s` keep their ordinary meaning while `p` stays unusable.

```c filename=a_new_block_at_a_freed_address_stays_usable.c
#include <stdlib.h>

int *id(int *x) { return x; }

int h(int *p) {
    unsigned long u = (unsigned long)p;
    free(p);
    int *q = malloc(4);
    if (q == 0) {
        return 0;
    }
    *q = 1;
    int x = 0;
    if ((unsigned long)q == u) {
        int *s = id(q);
        if (s == q) {
            x = *s - 1;
        }
    }
    free(q);
    return x;
}
```

```click
verifying "a_new_block_at_a_freed_address_stays_usable.c";

int32* id(int32* x) {
    ensures result == x;
}

int32 h(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0;
}
```

```expect
pass
```
