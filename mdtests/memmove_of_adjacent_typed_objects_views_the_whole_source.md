# memmove of adjacent typed objects views the whole source

Neighbouring elements and members do not overlap, so the call has the whole
source `before`. The contract also claims that the source's end stays in its
object. C converts the arguments to byte pointers implicitly, which keeps the
bounds of the element or member they came from.

```c filename=move.c
#include <string.h>
struct pair { int left; int right; };
struct rows { int x[2]; int y[2]; };
void next_int(int *a) { memmove(a, a + 1, sizeof(int)); }
void next_pointer(int **a) { memmove(a, a + 1, sizeof(int *)); }
void next_pair(struct pair *a) { memmove(a, a + 1, sizeof(struct pair)); }
void to_later(int *a) { memmove(a + 2, a + 1, sizeof(int)); }
void row(struct rows *r) { memmove(r->x, r->y, 2 * sizeof(int)); }
```

```click
verifying "move.c";

void next_int(int32* a) {
    owns a[0..2];
} by {
    step(memmove, { before: 4u64, after: 0u64 });
}

void next_pointer(int32** a) {
    owns a[0..2];
} by {
    step(memmove, { before: 8u64, after: 0u64 });
}

void next_pair(struct pair* a) {
    owns a[0..2];
} by {
    step(memmove, { before: 8u64, after: 0u64 });
}

void to_later(int32* a) {
    owns a[0..3];
} by {
    step(memmove, { before: 4u64, after: 0u64 });
}

void row(struct rows* r) {
    owns *r;
} by {
    step(memmove, { before: 8u64, after: 0u64 });
}
```

```expect
pass
```
