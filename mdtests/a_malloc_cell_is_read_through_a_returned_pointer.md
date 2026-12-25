# A `malloc` cell is read through a returned pointer

The first cell is written through one pointer and read through another that the
callee's contract states equal to it.

```c filename=same.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
int argument_and_result(void) {
    int *p = malloc(8);
    if (!p) return 3;
    int *z = same(p);
    p[0] = 3;
    int t = z[0];
    free(p);
    return t;
}
int two_results(void) {
    int *p = malloc(8);
    if (!p) return 3;
    int *y = same(p);
    int *z = same(p);
    y[0] = 3;
    int t = z[0];
    free(p);
    return t;
}
```

```click
verifying "same.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 argument_and_result() {
    ensures result == 3;
}

int32 two_results() {
    ensures result == 3;
}
```

```expect
pass
```
