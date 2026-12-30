# A copy of written bytes through a returned pointer writes padding

`z` is `d`, and every byte of `b` was written.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
struct record *id(struct record *d) { return d; }
int f(struct record *d, const unsigned char *b) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    struct record *z;
    z = id(d);
    memcpy(z, b, 8);
    r = p[1];
    return r;
}
```

```click
import click::bytes;

verifying "a.c";
struct record* id(struct record* d) { ensures result == d; }
int32 f(struct record* d, const uint8* b) {
    owns *d;
    views b[0..8];
    ensures result == result;
} by {
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_bytes(d as (uint8*), at(call(memcpy, 0).entry, b), 8u64));
    instantiate(forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((d as (uint8*))[k]) }, 1u64);
    apply(bytes::written_part(d as (uint8*), 8u64, 0u64, 1u64));
    apply(bytes::written_part(d as (uint8*), 8u64, 4u64, 4u64));
    apply(bytes::defined_signed(&d->c));
    apply(bytes::defined_signed(&d->x));
    have defined(d->c) by { close(); }
    have defined(d->x) by { close(); }
    have defined(p[1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
