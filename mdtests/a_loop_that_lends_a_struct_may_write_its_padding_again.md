# A loop that lends a struct may write its padding again

Each pass writes the byte after `copy` returns, so it is written at every head
and after the loop.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct record *o, struct record *q, const struct record *s, int n) {
    unsigned char *p = (unsigned char *)(void *)o;
    p[1] = 5;
    for (int i = 0; i < n; i++) {
        copy(q, s);
        p[1] = 6;
    }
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
int32 f(struct record* o, struct record* q, const struct record* s, int32 n) {
    owns *o;
    views *s;
    requires q == o;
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
pass
```
