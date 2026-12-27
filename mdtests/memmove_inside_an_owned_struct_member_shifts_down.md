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
  step(memmove, { before: 0u64, after: 4u64 });
}

void shift_between(struct between* a) {
  owns *a;
  ensures a->before == old(a->before);
  ensures a->after == old(a->after);
} by {
  step(memmove, { before: 0u64, after: 4u64 });
}

void shift_first_of_two(struct between* a) {
  owns a[0..2];
  ensures a[1].before == old(a[1].before);
} by {
  step(memmove, { before: 0u64, after: 4u64 });
}
```

```expect
pass
```
