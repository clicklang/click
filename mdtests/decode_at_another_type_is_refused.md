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
    apply(bytes::defined_unsigned(s));
    have defined(s[0]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined(((s as Pointer) as (uint8*))[k]) } by { close(); }
    apply(bytes::decode_unsigned(s));
    step();
    apply(bytes::copied_bytes(d as (uint8*), at(statement(0).entry, s as (uint8*)), 4u64));
    apply(bytes::decode_signed(d));
    apply(bytes::defined_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}
```

```expect
fail: unclosed goal
```
