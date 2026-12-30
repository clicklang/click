# A loop keeps the elements `memset` wrote, in pieces

The loop owns the same bytes as two ranges.

```c filename=a_loop_keeps_the_elements_memset_wrote_in_pieces.c
#include <string.h>
int f(short *p, int n) {
    int i = 0;
    memset(p, 0, 6);
    while (i < n) { i = i + 1; }
    return p[2];
}
```

```click
verifying "a_loop_keeps_the_elements_memset_wrote_in_pieces.c";
import click::c::string;

int32 f(int16* p, int32 n) {
    requires 0 <= n;
    consumes uninitialized(p[0..4]);
} by {
    step();
    step();
    step();
    loop {
        owns p[0..2];
        owns p[2..4];
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
}
```

```expect
pass
```
