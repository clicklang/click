# A copy of some of the bytes does not give the value

Two of the four bytes are copied, so the two snapshots of the whole `int` are not
equal.

```c filename=copy.c
#include <string.h>

void copy(int *d, const int *s) {
    memcpy(d, s, 2);
}
```

```click
import click::bytes;

verifying "copy.c";

void copy(int32 *d, const int32 *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_signed(s));
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}
```

```expect
fail: could not establish `defined(d[0])`
```
