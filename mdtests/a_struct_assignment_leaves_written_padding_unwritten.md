# A struct assignment leaves written padding unwritten

Assignment supplies no padding bits: a compiler may copy the padding of `*s`,
which nothing need have written.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *d, const struct record *s) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    *d = *s;
    r = p[1];
    return r;
}
```

```click
import click::bytes;

verifying "a.c";
void copy1(struct record* d, const struct record* s) {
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
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
