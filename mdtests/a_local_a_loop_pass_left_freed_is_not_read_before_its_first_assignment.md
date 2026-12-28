# a local a loop pass left freed is not read before its first assignment

Only one path gives `d` a value before the loop, and no pass reads it before
assigning it, so leaving it freed is fine.

```c filename=t.c
#include <stdlib.h>
int f(int n) {
    int i = 0;
    int *d;
    if (n) d = 0;
    while (i < 2) {
        d = malloc(4);
        if (d == 0) return 1;
        free(d);
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32 n) {
    ensures 0 == 0;
} by {
    step(); step(); step();
    branch { true => { step(); } false => { } }
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
