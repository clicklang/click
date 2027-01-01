# A new block is compared with a pointer whose element a resource owns

`owns q[0];` shows the pointer live as `owns q[0..1];` does, also when the
resource holds nothing for a null pointer.

```c filename=t.c
#include <stdlib.h>
int f(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource maybe(q: int32*) {
    if q != 0 {
        owns q[0];
    }
}

int32 f(int32* q) {
    owns maybe(q);
    views q[0..1];
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
