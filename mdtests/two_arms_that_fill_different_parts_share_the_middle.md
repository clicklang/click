# Two arms that fill different parts share the middle

One arm fills `p[0..3]`, the other `p[1..4]`. Both write `p[1]`.

```c filename=two_arms_that_fill_different_parts_share_the_middle.c
#include <string.h>
void fill(int *q, int k);
int f(int *p, int n, int c) {
    int i = 0;
    if (c) { fill(p, 3); } else { fill(p + 1, 3); }
    while (i < n) { i = i + 1; }
    return p[1];
}
```

```click
verifying "two_arms_that_fill_different_parts_share_the_middle.c";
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
    loop {
        owns p[0..4];
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
}
```

```expect
pass
```
