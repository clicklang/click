# A loop that lends plain bytes as a struct leaves padding unwritten

`owns o[0..8]` promises every byte written, and `copy` gives only the fields
back. The loop head has no record of a struct there at all.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(unsigned char *o, struct record *d, const struct record *s, int n) {
    for (int i = 0; i < n; i++)
        copy(d, s);
    return o[1];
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
int32 f(uint8* o, struct record* d, const struct record* s, int32 n) {
    owns o[0..8];
    views *s;
    requires o == (d as (uint8*));
    requires aligned(d, 4);
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
