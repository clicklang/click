# A store after the copy ends what the copy gave

The law reads the destination where it is applied, here after the store.

```c filename=copy.c
#include <string.h>

void copy(int *d, const int *s) {
    memcpy(d, s, sizeof(*d));
    *d = 7;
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
    step();
    apply(bytes::decode_signed(d));
    step();
    close();
}
```

```expect
fail: unclosed goal
```
