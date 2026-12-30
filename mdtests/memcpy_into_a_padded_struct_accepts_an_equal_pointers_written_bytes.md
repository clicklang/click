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
    have forall (k: uint64) { 0u64 <= k and k < 1u64 implies defined((d as (uint8*))[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < 8u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((d as (uint8*))[k]) }, k);
                close();
            }
        }
    }
    have forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined(((d as (uint8*)) + 4)[k]) } by {
        intro() {
            intro() {
                have 0u64 <= 4u64 + k and to_integer(4u64 + k) < 8 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((d as (uint8*))[k]) }, 4u64 + k);
                have defined((d as (uint8*))[4u64 + k]) by { close(); }
                have (d as (uint8*)) + (4u64 + k) == ((d as (uint8*)) + 4) + k by { close(); }
                close();
            }
        }
    }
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
