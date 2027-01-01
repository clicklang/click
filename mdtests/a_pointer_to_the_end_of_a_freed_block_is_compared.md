# A pointer to the end of a freed block is compared

`s` is one past the end of the block at `p`, and the `free` does not change its value.

```c filename=t.c
#include <stdlib.h>
int *id(int *x);
int f(int *p) {
    int *s = id(p + 1);
    free(p);
    return s == 0;
}
```

```click
verifying "t.c";
extern int32* id(int32* x) {
    ensures result == x;
}
int32 f(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p + 1 != 0;
    ensures result == 0;
}
```

```expect
pass
```
