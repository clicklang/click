# Elements cleared after an inner loop left them freed are usable

The outer pass clears both elements that the inner loop may leave freed.

```c filename=t.c
#include <stdlib.h>
int f(int **a) {
    int n = 0;
    int i = 0;
    while (n < 2) {
        i = 0;
        while (i < 2) {
            int *m = malloc(4);
            if (m != 0) {
                a[i] = m;
                free(m);
            }
            i = i + 1;
        }
        a[0] = 0;
        a[1] = 0;
        n = n + 1;
    }
    return a[1] == 0;
}
```

```click
verifying "t.c";

int32 f(int32** a) {
    owns a[0..4];
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= n and n <= 2;
        invariant 0 <= i and i <= 2;
        decreases 2 - n;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= n and n <= 2;
                invariant 0 <= i and i <= 2;
                decreases 2 - i;
            }
        }
    }
}
```

```expect
pass
```
