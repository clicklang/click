# A callee may leave a lent struct's padding unwritten

`copy` holds `owns *d`, which promises only the fields back, so the byte
`caller` wrote before the call is not known written after it.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int caller(const struct record *s) {
    struct record a;
    unsigned char *p = (unsigned char *)(void *)&a;
    a.c = 1;
    a.x = 2;
    p[1] = 5;
    copy(&a, s);
    return p[1];
}
```

```click
import click::bytes;

verifying "padding.c";
void copy(struct record* d, const struct record* s) {
    owns *d;
    views *s;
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
int32 caller(const struct record* s) {
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
