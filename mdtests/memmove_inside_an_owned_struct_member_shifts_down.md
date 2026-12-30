# `memmove` shifts an array member down when the whole struct is owned

`owns *a` counts structs and `memmove` states its byte ranges in `uint64`
positions. The bytes read past the destination, `a->x[12u64..16u64]`, are inside
the one struct owned, whether or not other members come first.

```c filename=shift.c
#include <string.h>

struct only { int x[4]; };
struct between { int before; int x[4]; int after; };

void shift_only(struct only *a) {
    memmove(a->x, a->x + 1, 12);
}

void shift_between(struct between *a) {
    memmove(a->x, a->x + 1, 12);
}

void shift_first_of_two(struct between *a) {
    memmove(a->x, a->x + 1, 12);
}
```

```click
import click::bytes;

verifying "shift.c";

void shift_only(struct only* a) {
  owns *a;
  ensures true;
} by {
  have defined(a->x[1]) by { close(); }
  have defined(a->x[2]) by { close(); }
  have defined(a->x[3]) by { close(); }
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(old(&a->x[1])));
  apply(bytes::decode_signed(old(&a->x[2])));
  apply(bytes::decode_signed(old(&a->x[3])));
  apply(bytes::decode_signed(&a->x[0]));
  apply(bytes::decode_signed(&a->x[1]));
  apply(bytes::decode_signed(&a->x[2]));
  have defined(a->x[0]) by { close(); }
  have defined(a->x[1]) by { close(); }
  have defined(a->x[2]) by { close(); }
  step();
  close();
}

void shift_between(struct between* a) {
  owns *a;
  ensures a->before == old(a->before);
  ensures a->after == old(a->after);
} by {
  have defined(a->x[1]) by { close(); }
  have defined(a->x[2]) by { close(); }
  have defined(a->x[3]) by { close(); }
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(old(&a->x[1])));
  apply(bytes::decode_signed(old(&a->x[2])));
  apply(bytes::decode_signed(old(&a->x[3])));
  apply(bytes::decode_signed(&a->x[0]));
  apply(bytes::decode_signed(&a->x[1]));
  apply(bytes::decode_signed(&a->x[2]));
  have defined(a->x[0]) by { close(); }
  have defined(a->x[1]) by { close(); }
  have defined(a->x[2]) by { close(); }
  step();
  close();
}

void shift_first_of_two(struct between* a) {
  owns a[0..2];
  ensures a[1].before == old(a[1].before);
} by {
  have defined(a->x[1]) by { close(); }
  have defined(a->x[2]) by { close(); }
  have defined(a->x[3]) by { close(); }
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::representation_part(a->x as (uint8*), old((a->x + 1) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(old(&a->x[1])));
  apply(bytes::decode_signed(old(&a->x[2])));
  apply(bytes::decode_signed(old(&a->x[3])));
  apply(bytes::decode_signed(&a->x[0]));
  apply(bytes::decode_signed(&a->x[1]));
  apply(bytes::decode_signed(&a->x[2]));
  have defined(a->x[0]) by { close(); }
  have defined(a->x[1]) by { close(); }
  have defined(a->x[2]) by { close(); }
  step();
  close();
}
```

```expect
pass
```
