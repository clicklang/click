# An allocation stored in a global is named by its region

`h = malloc(4)` stores the result in memory, with no local between. The region
that allocated it names it, as it does for a local, and keeps the name after
`h` is overwritten.

```c filename=t.c
#include <stdlib.h>
int *h;
void f(void) {
    h = malloc(4);
    int *t = h;
    h = 0;
    if (t) free(t);
}
```

```click
verifying "t.c";
void f() {
    owns h;
    ensures h == 0;
} by {
    step();
    have statement(0).result == h;
    step();
    step();
    have statement(0).result == t;
}
```

```expect
pass
```
