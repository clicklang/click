# What `memset` wrote stays written past a branch

One arm writes another element after it.

```c filename=what_memset_wrote_stays_written_past_a_branch.c
#include <string.h>
void fill(int *q, int k);
int f(int *p, int n, int c) {
    int i = 0;
    memset(p + 1, 0, 8);
    if (c) { fill(p, 1); } else {  }
    while (i < n) { i = i + 1; }
    return p[2];
}
```

```click
verifying "what_memset_wrote_stays_written_past_a_branch.c";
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
    step();
    branch {
        true => { step(); }
        false => { }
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
