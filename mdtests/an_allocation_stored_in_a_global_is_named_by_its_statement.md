# An allocation stored in a global is named by its statement

`statement(0).result` is what `malloc` returned, whether its target is a local
or a global. It keeps that value after the global is assigned again.

```c filename=t.c
#include <stdlib.h>
int *h;
int replaced(void) {
    h = malloc(4);
    int *t = h;
    h = 0;
    if (t) free(t);
    return 0;
}
```

```click
verifying "t.c";

int32 replaced() {
    owns h;
    ensures result == 0;
} by {
    step();
    have stored: statement(0).result == h by close();
    step();
    step();
    step();
    have kept: statement(0).result == t by close();
    if t != 0 {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
