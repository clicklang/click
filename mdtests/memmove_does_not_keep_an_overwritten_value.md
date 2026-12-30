# memmove does not keep an overwritten value

```c filename=move.c
#include <string.h>
int f(void) {
    int a[2];
    a[0] = 1; a[1] = 2;
    memmove(a, a + 1, 4);
    return a[0];
}
```

```click
import click::bytes;

verifying "move.c";

int32 f() {
    ensures result == 1;
} by {
    step_until(statement(3).entry);
    apply(bytes::decode_signed(&a[1]));
    have defined(a[1]) by { close(); }
    step(memmove, { before: 0u64, after: 4u64 });
    apply(bytes::decode_signed(&a[0]));
    have defined(a[0]) by { close(); }
    step();
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
