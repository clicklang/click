# A freed pointer may equal a new allocation

`old` may be a pointer the caller has freed, whose storage `malloc` returns
again. So nothing decides `old == q` until the contract says `old` points to
live memory.

```c filename=a_freed_pointer_may_equal_a_new_allocation.c
#include <stdlib.h>

int same(int *old) {
    int *q = malloc(16);
    if (q == 0) return 0;
    int r = 0;
    if (old == q) r = 7;
    free(q);
    return r;
}

int reuse(void) {
    int *p = malloc(16);
    if (p == 0) return 0;
    free(p);
    return same(p);
}
```

```click
verifying "a_freed_pointer_may_equal_a_new_allocation.c";

int32 same(int32* old) {
    ensures result == 0;
}

int32 reuse() {
    ensures result == 0;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
