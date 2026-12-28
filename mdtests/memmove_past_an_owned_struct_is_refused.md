# `memmove` cannot read past the array member it is given

The source runs one element past `a->x`. Owning the whole struct, whose next
member holds those bytes, does not let the range leave the array.

```c filename=shift.c
#include <string.h>

struct between { int x[4]; int after; };

void shift_too_far(struct between *a) {
    memmove(a->x, a->x + 1, 16);
}
```

```click
import click::bytes;

verifying "shift.c";

void shift_too_far(struct between* a) {
  owns *a;
  ensures true;
} by {
  step(memmove, { before: 0u64, after: 4u64 });
}
```

```expect
fail: reaches outside the 16-byte subobject
```
