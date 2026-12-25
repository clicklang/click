# `decode` has no law for floats yet

The integer laws take a signed or an unsigned integer type.

```c filename=copy.c
#include <string.h>

void copy(float *d, const float *s) {
    memcpy(d, s, sizeof(*d));
}
```

```click
import click::bytes;

verifying "copy.c";

void copy(float *d, const float *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_signed(s));
    step();
    apply(bytes::decode_signed(d));
    step();
    close();
}
```

```expect
fail: type `float` does not satisfy `intn`
```
