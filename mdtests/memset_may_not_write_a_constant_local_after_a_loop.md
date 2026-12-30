# memset may not write a constant local after a loop

The loop's invariant is all that says where `r` points.

```c filename=t.c
#include <string.h>
void f(void) {
    const int k = 1;
    int *r = (int *)&k;
    int i = 0;
    while (i < 1) {
        r = (int *)&k;
        i = i + 1;
    }
    memset(r, 0, 4);
}
```

```click
verifying "t.c";
void f() { ensures 0 == 0; } by {
    step_until(loop(0).entry);
    loop {
        decreases 1 - i;
        invariant 0 <= i and i <= 1;
        invariant r == &k;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: mutable footprint covers read-only storage
```
