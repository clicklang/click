# A loop does not write the elements `memset` left

`memset` wrote six bytes, so `p[3]` is unwritten after the loop too.

```c filename=a_loop_does_not_write_the_elements_memset_left.c
#include <string.h>
int f(short *p, int n) {
    int i = 0;
    memset(p, 0, 6);
    while (i < n) { i = i + 1; }
    return p[3];
}
```

```click
verifying "a_loop_does_not_write_the_elements_memset_left.c";
import click::c::string;

int32 f(int16* p, int32 n) {
    requires 0 <= n;
    consumes uninitialized(p[0..4]);
} by {
    step();
    step();
    step();
    loop {
        owns p[0..4];
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
