# A call shows a member's element inside a block whose size is a variable

The block has 4 bytes, so `p->z + i` is past its end. `h`'s conclusion follows
from its requirement; were the call accepted, it would contradict the block's
size, and `f` would be proved to return 9 where it returns 3.

```c filename=run.c
#include <stdlib.h>

struct s { int x; int z[6]; };

int h(struct s *p, int i) {
    return 3;
}

int f(int n, int i) {
    struct s *p = malloc(n);
    if (p == 0) {
        return 9;
    }
    int r = h(p, i);
    free(p);
    return r;
}

int top(void) {
    return f(4, 1);
}
```

```click
verifying "run.c";

int32 h(struct s* p, int32 i) {
    requires i == 1;
    requires defined(p->z + i);
    ensures defined((p as (int32*)) + 2);
    ensures result == 3;
}

int32 f(int32 n, int32 i) {
    requires n == 4;
    requires i == 1;
    ensures result == 9;
}

int32 top() {
    ensures result == 9;
}
```

```expect
fail: `defined((p->z + i))`
```
