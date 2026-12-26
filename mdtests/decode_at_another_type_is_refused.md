# Equal snapshots decode alike only at one type

`decode<uint32>` and `decode<int32>` are different functions, and no law relates
them.

```c filename=copy.c
#include <string.h>

void copy(int *d, const unsigned int *s) {
    memcpy(d, s, sizeof(*d));
}
```

```click
import click::bytes;

verifying "copy.c";

void copy(int32 *d, const uint32 *s) {
    owns *d;
    views *s;
    ensures to_integer(d[0]) == to_integer(old(s[0]));
} by {
    apply(bytes::decode_unsigned(s));
    step();
    apply(bytes::decode_signed(d));
    step();
    close();
}
```

```expect
fail: unclosed goal
```
