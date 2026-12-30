# An integer's bytes are not shown to be a pointer

The bytes of `w` are those of `m`, so `p` would be a pointer to the freed block.
No law makes a pointer of an integer's written bytes, so `p` may not be read.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int f(void) {
    int *m = malloc(4);
    if (m == 0) return 0;
    unsigned long w = (unsigned long)m;
    int *p = 0;
    memcpy(&p, &w, 8);
    free(m);
    return (unsigned long)p == 5;
}
```

```click
import click::bytes;

verifying "t.c";

int32 f() {
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::defined_unsigned(&w));
    have defined((&w)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&p));
    have defined((&p)[0]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `defined((&p)[0])`
```
