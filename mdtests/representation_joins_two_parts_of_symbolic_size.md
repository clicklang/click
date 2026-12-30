# A copy made in two parts of any size is one copy

The parts have `n` and `m` bytes. `to_integer(n) <= to_integer(n + m)` says the
computed end does not wrap; `n <= n + m` would compare exact integers and say
nothing.

```c filename=append.c
#include <string.h>

void append(unsigned char *d, const unsigned char *s, size_t n, size_t m) {
    memcpy(d, s, n);
    memcpy(d + n, s + n, m);
}
```

```click
import click::bytes;
import click::separation;

verifying "append.c";

void append(uint8 *d, const uint8 *s, uint64 n, uint64 m) {
    requires d != 0;
    requires s != 0;
    requires 0 < m;
    requires to_integer(n) <= to_integer(n + m);
    owns d[0..n + m];
    views s[0..n + m];
    ensures representation(d[0..n + m]) == old(representation(s[0..n + m]));
} by {
    step();
    have separate(statement(0).footprint, memory(s[0u64..n + m])) by close();
    have representation(s, 0u64, n + m) == old(representation(s, 0u64, n + m)) by close();
    apply(bytes::representation_slice(s, old(s), 0u64, n + m, n, n + m));
    apply(bytes::representation_shift(s, n, m));
    step();
    apply(separation::separate_adjacent_ranges(d, 0u64, n, n + m));
    have separate(statement(1).footprint, memory(d[0u64..n])) by close();
    have representation(d, 0u64, n)
        == at(statement(1).entry, representation(d, 0u64, n)) by close();
    apply(bytes::representation_shift(d, n, m));
    apply(bytes::representation_join(d, old(s), 0u64, n, n + m));
    apply(bytes::copied_bytes(d, old(s), n + m));
    step();
    close();
}
```

```expect
pass
```
