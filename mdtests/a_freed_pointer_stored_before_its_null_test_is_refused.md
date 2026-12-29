# A freed pointer stored before its null test is refused

`a[1]` got the pointer before the program tested it for null. It is still a
pointer to the block that `free` ended, so comparing it is undefined.

```c filename=t.c
#include <stdlib.h>
int f(int **a) {
    int *m = malloc(4);
    a[1] = m;
    if (m == 0) return 0;
    free(m);
    return a[1] == 0;
}
```

```click
verifying "t.c";

int32 f(int32** a) {
    owns a[0..2];
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
