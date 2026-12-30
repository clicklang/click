# Another pointer that a contract keeps is compared after a free

`keep` promises that `a[1]` is the pointer it was, a copy of `a[2]`. Freeing `m`
does not end it.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
void keep(int **a);
int f(int **a) {
    int *m = malloc(8);
    if (m == 0) return 0;
    a[2] = a[3];
    memcpy(&a[1], &a[2], 8);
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
    step();
    apply(bytes::decode_pointer(&a[2]));
    have defined(a[2]) by { close(); }
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
