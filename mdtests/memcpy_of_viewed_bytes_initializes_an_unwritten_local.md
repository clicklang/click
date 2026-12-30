# `memcpy` from viewed bytes makes an unwritten integer local readable

`views raw[0..4]` promises four written bytes. The declaration of `x` fixes the
type they are read at, so the read is valid. The copy does not state which
integer they make.

```c filename=copy.c
#include <string.h>

unsigned int load(const unsigned char *raw) {
    unsigned int x;
    memcpy(&x, raw, sizeof(x));
    return x;
}
```

```click
import click::bytes;

verifying "copy.c";
uint32 load(const uint8* raw) {
    views raw[0..4];
    ensures result == result;
} by {
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_bytes((&x) as (uint8*), old(raw), 4u64));
    apply(bytes::defined_unsigned(&x));
    step();
    close();
}
```

```expect
pass
```
