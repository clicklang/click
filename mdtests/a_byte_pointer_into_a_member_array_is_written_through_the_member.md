# A byte pointer into a member array is written through the member

C converts `r->x` to a byte pointer that stays inside `x`. A proof can write
that pointer through the member, and a position in it as a byte offset from
there, for a struct the pointer names and for one at a variable index.

```c filename=move.c
#include <string.h>
struct rows { int before; int x[4]; };
void named(struct rows *r) { memmove(r->x, r->x + 1, 12); }
void indexed(struct rows *r, int i) { memmove(r[i].x, r[i].x + 1, 12); }
```

```click
import click::bytes;

verifying "move.c";

void named(struct rows* r) {
  owns *r;
} by {
  have defined(r->x[1]) by { close(); }
  have defined(r->x[2]) by { close(); }
  have defined(r->x[3]) by { close(); }
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(r->x as (uint8*), old((r->x + 1) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::representation_part(r->x as (uint8*), old((r->x + 1) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::representation_part(r->x as (uint8*), old((r->x + 1) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(old(&r->x[1])));
  apply(bytes::decode_signed(old(&r->x[2])));
  apply(bytes::decode_signed(old(&r->x[3])));
  apply(bytes::decode_signed(&r->x[0]));
  apply(bytes::decode_signed(&r->x[1]));
  apply(bytes::decode_signed(&r->x[2]));
  have defined(r->x[0]) by { close(); }
  have defined(r->x[1]) by { close(); }
  have defined(r->x[2]) by { close(); }
  have click::bytes::equal(((&(r->x) as Pointer) as (uint8 *)), 0u64,
      old(byte_offset(((&(r->x) as Pointer) as (uint8 *)), 4)), 0u64, 12u64) by { close(); }
}

void indexed(struct rows* r, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns r[0..2];
} by {
  have forall (k: int32) { 0 <= k and k < 2 implies defined(r[k].x[1]) } by { close(); }
  instantiate(forall (k: int32) { 0 <= k and k < 2 implies defined(r[k].x[1]) }, i);
  have forall (k: int32) { 0 <= k and k < 2 implies defined(r[k].x[2]) } by { close(); }
  instantiate(forall (k: int32) { 0 <= k and k < 2 implies defined(r[k].x[2]) }, i);
  have forall (k: int32) { 0 <= k and k < 2 implies defined(r[k].x[3]) } by { close(); }
  instantiate(forall (k: int32) { 0 <= k and k < 2 implies defined(r[k].x[3]) }, i);
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(r[i].x as (uint8*), old((r[i].x + 1) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::representation_part(r[i].x as (uint8*), old((r[i].x + 1) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::representation_part(r[i].x as (uint8*), old((r[i].x + 1) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(old(&r[i].x[1])));
  apply(bytes::decode_signed(old(&r[i].x[2])));
  apply(bytes::decode_signed(old(&r[i].x[3])));
  apply(bytes::decode_signed(&r[i].x[0]));
  apply(bytes::decode_signed(&r[i].x[1]));
  apply(bytes::decode_signed(&r[i].x[2]));
  have defined(r[i].x[0]) by { close(); }
  have defined(r[i].x[1]) by { close(); }
  have defined(r[i].x[2]) by { close(); }
  have click::bytes::equal(((&((r + i)->x) as Pointer) as (uint8 *)), 0u64,
      old(byte_offset(((&((r + i)->x) as Pointer) as (uint8 *)), 4)), 0u64, 12u64) by { close(); }
}
```

```expect
pass
```
