# A copied pointer that a contract keeps is not compared after the free

`keep` promises that `a[1]` is the pointer it was. That was a copy of `m`, which is
freed by the comparison, although no step of the proof says so.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
void keep(int **a);
int f(int **a) {
    int *m = malloc(8);
    if (m == 0) return 0;
    memcpy(&a[1], &m, 8);
    keep(a);
    free(m);
    return a[1] == 0;
}
```

```click
import click::bytes;

verifying "t.c";

extern void keep(int32** a) {
    consumes uninitialized(a[1..2]);
    produces a[1..2];
    ensures a[1] == old(a[1]);
}

int32 f(int32** a) {
    owns a[0..4];
    ensures 0 == 0;
} by {
    step(); step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    apply(bytes::decode_pointer(&m));
    have defined((&m)[0]) by { close(); }
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
