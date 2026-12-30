# A copy of a freed pointer is not compared with null

`memcpy` left the pointer in `a[1]`, and an assignment took it on to `a[2]`.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int f(int **a) {
    int *m = malloc(4);
    if (m == 0) return 0;
    memcpy(&a[1], &m, 8);
    a[2] = a[1];
    free(m);
    return a[2] == 0;
}
```

```click
import click::bytes;

verifying "t.c";

int32 f(int32** a) {
    owns a[0..3];
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_pointer(&m));
    have defined((&m)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&a[1]));
    have defined(a[1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
