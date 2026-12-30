# The members of a copied struct read back through `decode`

`bytes::representation_slice` cuts the copied range to one member's bytes. A
member after the first starts at its own address, so
`bytes::representation_shift` relates its bytes to the range inside the struct.

```c filename=copy.c
#include <string.h>

struct pair {
    int x;
    int y;
};

void copy(struct pair *d, const struct pair *s) {
    memcpy(d, s, sizeof(*d));
}
```

```click
import click::bytes;

verifying "copy.c";

void copy(struct pair *d, const struct pair *s) {
    owns *d;
    views *s;
    ensures d->x == old(s->x);
    ensures d->y == old(s->y);
} by {
    apply(bytes::representation_shift(s as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(&s->x));
    apply(bytes::decode_signed(&s->y));
    have defined(s->x) by { close(); }
    have defined(s->y) by { close(); }
    step();
    apply(bytes::representation_slice(d as (uint8*), old(s as (uint8*)), 0u64, 8u64, 0u64, 4u64));
    apply(bytes::representation_slice(d as (uint8*), old(s as (uint8*)), 0u64, 8u64, 4u64, 8u64));
    apply(bytes::representation_shift(d as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(&d->x));
    apply(bytes::decode_signed(&d->y));
    have defined(d->x) by { close(); }
    have defined(d->y) by { close(); }
    step();
    close();
}
```

```expect
pass
```
