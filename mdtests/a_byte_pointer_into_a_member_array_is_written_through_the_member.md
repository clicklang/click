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
  step(memmove, { before: 0u64, after: 4u64 });
  have click::bytes::equal(((&(r->x) as Pointer) as (uint8 *)), 0u64,
      old(byte_offset(((&(r->x) as Pointer) as (uint8 *)), 4)), 0u64, 12u64) by { close(); }
}

void indexed(struct rows* r, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns r[0..2];
} by {
  step(memmove, { before: 0u64, after: 4u64 });
  have click::bytes::equal(((&((r + i)->x) as Pointer) as (uint8 *)), 0u64,
      old(byte_offset(((&((r + i)->x) as Pointer) as (uint8 *)), 4)), 0u64, 12u64) by { close(); }
}
```

```expect
pass
```
