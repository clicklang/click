# One arm fills by `memset` past what the other fills

Only the `memset` writes `p[3]`.

```c filename=one_arm_fills_by_memset_past_what_the_other_fills.c
#include <string.h>
void fill(int *q, int k);
int f(int *p, int n, int c) {
    int i = 0;
    if (c) { fill(p, 3); } else { memset(p + 1, 0, 12); }
    return p[3];
}
```

```click
verifying "one_arm_fills_by_memset_past_what_the_other_fills.c";
import click::c::string;

extern void fill(int32* q, int32 k) {
    requires 0 <= k;
    consumes uninitialized(q[0..k]);
    produces q[0..k];
}

int32 f(int32* p, int32 n, int32 c) {
    requires 0 <= n;
    consumes uninitialized(p[0..4]);
} by {
    step();
    step();
    branch {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
