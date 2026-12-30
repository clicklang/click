# A block stored in a member is not used before it is checked

`malloc` may have returned null, whichever expression stored its result.

```c filename=unchecked.c
#include <stdlib.h>
struct box { char *p; };
void f(struct box *b) {
    b->p = (char *)malloc(16);
    b->p[0] = 7;
    free(b->p);
    b->p = 0;
}
```

```click
verifying "unchecked.c";

void f(struct box* b) {
    owns b->p;
}
```

```expect
fail: missing resource fact `owns <pointer A>[0..1]`
```
