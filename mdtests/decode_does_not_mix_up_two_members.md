# A copied member does not read as another member

With the same laws applied as in
[the accepted copy](decode_reads_the_members_of_a_copied_struct.md), `d->x` is
still not the old `s->y`.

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
    ensures d->x == old(s->y);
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
fail: unclosed goal
```
