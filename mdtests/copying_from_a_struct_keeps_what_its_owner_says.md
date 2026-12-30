# Copying from a struct keeps what its owner says

`memcpy` views its source as `uninitialized(...)`, since it may copy unwritten bytes. The caller
still holds `*s`, whose fields are written, and `o[4]` is a byte of `s->x`.

```c filename=copying_from_a_struct_keeps_what_its_owner_says.c
#include <string.h>
struct P { char c; int x; };
int f(struct P *s, struct P *t, unsigned char *o) { memcpy(t, s, 8); return o[4]; }
```

```click
import click::bytes;

verifying "copying_from_a_struct_keeps_what_its_owner_says.c";
int32 f(struct P* s, struct P* t, uint8* o) {
    requires (s as (uint8*)) == o;
    owns *s;
    owns *t;
} by {
    apply(bytes::decode_signed(&s->c));
    apply(bytes::decode_signed(&s->x));
    have defined(s->c) by { close(); }
    have defined(s->x) by { close(); }
    step();
    apply(bytes::representation_part(t as (uint8*), old(s as (uint8*)), 8u64, 0u64, 1u64));
    apply(bytes::representation_part(t as (uint8*), old(s as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(&t->c));
    apply(bytes::decode_signed(&t->x));
    have defined(t->c) by { close(); }
    have defined(t->x) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
