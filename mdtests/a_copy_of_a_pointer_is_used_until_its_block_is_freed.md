# A copy of a pointer is used until its block is freed

Copies are compared before the `free`, or after another value took their place.
A cell beside the copy, and a copy of another pointer, are not affected.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int before(int **a) {
    int *m = malloc(4);
    a[1] = m;
    if (m == 0) return 0;
    memcpy(&a[2], &m, 8);
    int r = a[1] == 0;
    int s = a[2] == 0;
    free(m);
    return r + s;
}

int replaced(int **a, int *q) {
    int *m = malloc(4);
    a[1] = m;
    if (m == 0) return 0;
    memcpy(&a[2], &m, 8);
    a[1] = q;
    a[2] = 0;
    free(m);
    return (a[1] == 0) + (a[2] == 0);
}

int beside(int **a, int *q) {
    int *m = malloc(4);
    if (m == 0) return 0;
    int *p = q;
    memcpy(&a[1], &m, 8);
    memcpy(&a[2], &p, 8);
    free(m);
    return (a[0] == 0) + (a[2] == 0);
}
```

```click
verifying "t.c";

int32 before(int32** a) {
    owns a[0..3];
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

int32 replaced(int32** a, int32* q) {
    owns a[0..3];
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

int32 beside(int32** a, int32* q) {
    owns a[0..3];
    ensures 0 == 0;
} by {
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
pass
```
