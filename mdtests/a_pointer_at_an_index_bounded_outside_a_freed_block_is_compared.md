# A pointer at an index bounded outside a freed block is compared

`n` is a variable, but its lower bound puts `r` at or past the end of the freed
block, so `r` stays usable.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *r, int n) {
    free(p);
    return r == 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* r, int32 n) {
    requires r == p + n;
    requires n >= 3;
    consumes p[0..3];
    consumes allocation(p, 12);
    views r[0..1];
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
