# A copy made in two parts is one copy

The second `memcpy` promises the range from 0 at `d + 4`.
`bytes::representation_shift` makes that the range from 4 at `d`, and
`bytes::representation_join` adds it to the first part. Each copy is separate
from the snapshot the proof carries past it.

```c filename=append.c
#include <string.h>

void append(unsigned char *d, const unsigned char *s) {
    memcpy(d, s, 4);
    memcpy(d + 4, s + 4, 4);
}
```

```click
import click::bytes;
import click::separation;

verifying "append.c";

void append(uint8 *d, const uint8 *s) {
    owns d[0..8];
    views s[0..8];
    ensures representation(d[0..8]) == old(representation(s[0..8]));
} by {
    step();
    have separate(statement(0).footprint, memory(s[0u64..8u64])) by close();
    have representation(s, 0u64, 8u64) == old(representation(s, 0u64, 8u64)) by close();
    apply(bytes::representation_slice(s, old(s), 0u64, 8u64, 4u64, 8u64));
    apply(bytes::representation_shift(s, 4u64, 4u64));
    step();
    apply(separation::separate_adjacent_ranges(d, 0u64, 4u64, 8u64));
    have separate(statement(1).footprint, memory(d[0u64..4u64])) by close();
    have representation(d, 0u64, 4u64)
        == at(statement(1).entry, representation(d, 0u64, 4u64)) by close();
    apply(bytes::representation_shift(d, 4u64, 4u64));
    apply(bytes::representation_join(d, old(s), 0u64, 4u64, 8u64));
    apply(bytes::copied_bytes(d, old(s), 8u64));
    step();
    close();
}
```

```expect
pass
```
