# A new block a call may return is not compared with a pointer that may be stale

`pick` may return the block it was given, so `m == q` may compare a new block with
a pointer kept from a freed one. `pick` owns nothing, and its contract does not
say which pointer it returns.
`a_pointer_a_call_returns_in_place_of_a_new_block_is_compared.md` is the control.

```c filename=t.c
#include <stdlib.h>
int *pick(int *p, int c) {
    if (c > 0) {
        return p;
    }
    return 0;
}
int f(int *q, int c) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *m = pick(n, c);
    int d = m == q;
    free(n);
    return d;
}
```

```click
verifying "t.c";

int32* pick(int32* p, int32 c) {
    ensures result == p or result == 0;
}

int32 f(int32* q, int32 c) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
