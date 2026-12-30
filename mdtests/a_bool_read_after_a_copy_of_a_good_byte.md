# A `_Bool` read after a byte copy uses what the source held

The copied flag byte equals the source's, which is 0 or 1: `from_bytes`
requires it, and `views *v;` says it of a struct. `fill` proves the same byte
to return `*v` under `owns`; `raw` accepts any bytes and returns it raw.

```c filename=flag_copy.c
#include <string.h>

struct s { int a; _Bool b; };

int from_bytes(struct s *v, const unsigned char *x) {
    memcpy(v, x, 8);
    return v->b;
}

int from_struct(struct s *w, const struct s *v) {
    memcpy(w, v, 8);
    return w->b;
}

void fill(struct s *v, const unsigned char *x) {
    memcpy(v, x, 8);
}

void raw(struct s *v, const unsigned char *x) {
    memcpy(v, x, 8);
}
```

```click
import click::bytes;
verifying "flag_copy.c";

int32 from_bytes(struct s* v, const uint8* x) {
    owns *v;
    views x[0..8];
    requires x[4] <= 1u8;
    ensures result <= 1;
} by {
    step();
    apply(bytes::copied_bytes(v as (uint8*), old(x), 8u64));
    apply(bytes::written_part(v as (uint8*), 8u64, 0u64, 4u64));
    apply(bytes::defined_signed(&v->a));
    have defined(v->a) by { close(); }
    instantiate(forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((v as (uint8*))[k]) }, 4u64);
    have (0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }) by {
        close();
    }
    instantiate((0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }), 4u64);
    step();
    close();
}

int32 from_struct(struct s* w, const struct s* v) {
    owns *w;
    views *v;
    ensures result <= 1;
} by {
    have defined(v->a) by { close(); }
    apply(bytes::decode_signed(&v->a));
    have defined(v->b) by { close(); }
    have defined((v as (uint8*))[4u64]) by { close(); }
    step();
    apply(bytes::representation_part(w as (uint8*), old(v as (uint8*)), 8u64, 0u64, 4u64));
    apply(bytes::decode_signed(&w->a));
    have defined(w->a) by { close(); }
    apply(bytes::copied_byte(w as (uint8*), old(v as (uint8*)), 8u64, 4u64));
    have (0u64..8u64).all(|k| { (w as (uint8*))[0u64 + k] == old((v as (const uint8*))[0u64 + k]) }) by {
        close();
    }
    instantiate((0u64..8u64).all(|k| { (w as (uint8*))[0u64 + k] == old((v as (const uint8*))[0u64 + k]) }), 4u64);
    step();
    close();
}

void fill(struct s* v, const uint8* x) {
    owns *v;
    views x[0..8];
    requires x[4] <= 1u8;
    ensures 0 == 0;
} by {
    step();
    apply(bytes::copied_bytes(v as (uint8*), old(x), 8u64));
    apply(bytes::written_part(v as (uint8*), 8u64, 0u64, 4u64));
    apply(bytes::defined_signed(&v->a));
    have defined(v->a) by { close(); }
    instantiate(forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((v as (uint8*))[k]) }, 4u64);
    have (0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }) by {
        close();
    }
    instantiate((0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }), 4u64);
    step_until(function.exit);
    close();
}

void raw(struct s* v, const uint8* x) {
    owns uninitialized(*v);
    views x[0..8];
    ensures 0 == 0;
} by {
    step();
    apply(bytes::copied_bytes(v as (uint8*), old(x), 8u64));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
