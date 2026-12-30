# A copy into a padded struct from written bytes under another name

The bytes at `r` are initialized, so `s` names written bytes and the copy
leaves every field of `*d` written.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *d, unsigned char *s, unsigned char *r) {
    memcpy(d, s, sizeof(*d));
    return d->x;
}
```

```click
import click::bytes;

verifying "padding.c";
int32 f(struct record* d, uint8* s, uint8* r) {
    owns *d;
    requires s == r;
    views r[0..8];
    ensures result == result;
} by {
    step();
    apply(bytes::copied_bytes(d as (uint8*), old(s), 8u64));
    apply(bytes::written_part(d as (uint8*), 8u64, 0u64, 1u64));
    apply(bytes::written_part(d as (uint8*), 8u64, 4u64, 4u64));
    apply(bytes::defined_signed(&d->c));
    apply(bytes::defined_signed(&d->x));
    have defined(d->c) by { close(); }
    have defined(d->x) by { close(); }
    step();
    close();
}
```

```expect
pass
```
