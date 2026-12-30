# `memcpy` copies a padded struct between parameters

The padding goes across unwritten, which `owns *d` does not object to, and the
fields are as readable as before.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
    return d->x == d->x;
}
```

```click
import click::bytes;

verifying "padding.c";
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == 1;
} by {
    have defined(s->c) by { close(); }
    have defined(s->x) by { close(); }
    step();
    apply(bytes::representation_part(d as (uint8*), old(s as (uint8*)), 8u64, 0u64, 1u64));
    apply(bytes::representation_part(d as (uint8*), old(s as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(old(&s->c)));
    apply(bytes::decode_signed(old(&s->x)));
    apply(bytes::decode_signed(&d->c));
    apply(bytes::decode_signed(&d->x));
    have defined(d->c) by { close(); }
    have defined(d->x) by { close(); }
    step();
    close();
}
```

```expect
pass
```
