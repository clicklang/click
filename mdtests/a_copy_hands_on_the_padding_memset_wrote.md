# A copy hands on the padding memset wrote

`memset` writes every byte of `e`, padding included, so the copy does too.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
int f(struct record *d, struct record *e) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    memset(e, 0, 8);
    memcpy(d, e, 8);
    r = p[1];
    return r;
}
```

```click
import click::bytes;

verifying "a.c";
int32 f(struct record* d, struct record* e) {
    owns *d;
    owns *e;
    ensures result == result;
} by {
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_bytes(d as (uint8*), at(call(memcpy, 0).entry, e as (uint8*)), 8u64));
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
