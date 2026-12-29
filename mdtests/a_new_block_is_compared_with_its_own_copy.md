# A new block is compared with a pointer to itself

A copy, a stored copy and a place inside the block all come from it.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int f(struct box *b) {
    int *n = malloc(8);
    if (n == 0) {
        return 0;
    }
    int *c = n;
    b->p = n;
    int r = (c != n) + (b->p != n) + (n + 1 == c);
    b->p = 0;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(struct box* b) {
    owns b->p;
    ensures result == 0;
}
```

```expect
pass
```
