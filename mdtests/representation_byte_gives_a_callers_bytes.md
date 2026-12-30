# Equal snapshots give equal bytes

`copy` promises only an equal snapshot. Its callers get each byte from
`bytes::representation_byte`, and `bytes::equal` over the whole range.

```c filename=copy.c
#include <string.h>

void copy(unsigned char *d, const unsigned char *s, size_t n) {
    memcpy(d, s, n);
}

void one_byte(unsigned char *d, const unsigned char *s, size_t n, size_t i) {
    copy(d, s, n);
}

void every_byte(unsigned char *d, const unsigned char *s, size_t n) {
    copy(d, s, n);
}
```

```click
import click::bytes;

verifying "copy.c";

void copy(uint8 *d, const uint8 *s, uint64 n) {
    requires d != 0;
    requires s != 0;
    owns d[0..n];
    views s[0..n];
    ensures representation(d[0..n]) == old(representation(s[0..n]));
} by {
    step();
    apply(bytes::copied_bytes(d, old(s), n));
    step();
    close();
}

void one_byte(uint8 *d, const uint8 *s, uint64 n, uint64 i) {
    requires d != 0;
    requires s != 0;
    requires i < n;
    owns d[0..n];
    views s[0..n];
    ensures d[i] == old(s[i]);
} by {
    step();
    apply(bytes::copied_bytes(d, old(s), n));
    apply(bytes::representation_byte(d, old(s), 0u64, n, i));
    step();
    close();
}

void every_byte(uint8 *d, const uint8 *s, uint64 n) {
    requires d != 0;
    requires s != 0;
    owns d[0..n];
    views s[0..n];
    ensures bytes::equal(d, 0u64, old(s), 0u64, n);
} by {
    step();
    apply(bytes::copied_bytes(d, old(s), n));
    have (0u64..n).all(|k| { d[0u64 + k] == old(s[0u64 + k]) }) by {
        intro(k) {
            apply(bytes::representation_byte(d, old(s), 0u64, n, k));
            close();
        }
    }
    step();
    reveal(bytes::equal(d, 0u64, old(s), 0u64, n));
    close();
}
```

```expect
pass
```
