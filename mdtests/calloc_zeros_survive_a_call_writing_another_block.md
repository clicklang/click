# Calloc zeros survive a call writing another block

`set` writes only `other`, which is a different object from the block `p`
names.

```c filename=t.c
#include <stdlib.h>
void set(int *q) {
    *q = 5;
}
int f(int *given) {
    int other;
    int *p = calloc(2, 4);
    if (!p) return 0;
    set(&other);
    set(given);
    int r = p[1];
    free(p);
    return r;
}
```

```click
verifying "t.c";

void set(int32* q) {
    owns uninitialized(*q);
}

int32 f(int32* given) {
    owns *given;
    ensures result == 0;
}
```

```expect
pass
```
