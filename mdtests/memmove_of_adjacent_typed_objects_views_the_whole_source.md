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
import click::bytes;

verifying "move.c";

void next_int(int32* a) {
    owns a[0..2];
} by {
    have defined(a[1]) by { close(); }
    step(memmove, { before: 4u64, after: 0u64 });
    apply(bytes::decode_signed(old(a + 1)));
    apply(bytes::decode_signed(a + 0));
    have defined(a[0]) by { close(); }
    step();
    close();
}

void next_pointer(int32** a) {
    owns a[0..2];
} by {
    have defined(a[1]) by { close(); }
    step(memmove, { before: 8u64, after: 0u64 });
    apply(bytes::decode_pointer(old(a + 1)));
    apply(bytes::decode_pointer(a + 0));
    have defined(a[0]) by { close(); }
    step();
    close();
}

void next_pair(struct pair* a) {
    owns a[0..2];
} by {
    have defined(a[1].left) by { close(); }
    have defined(a[1].right) by { close(); }
    step(memmove, { before: 8u64, after: 0u64 });
    apply(bytes::representation_part(a as (uint8*), old((a + 1) as (uint8*)), 8u64, 0u64, 4u64));
    apply(bytes::representation_part(a as (uint8*), old((a + 1) as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(old(&a[1].left)));
    apply(bytes::decode_signed(old(&a[1].right)));
    apply(bytes::decode_signed(&a[0].left));
    apply(bytes::decode_signed(&a[0].right));
    have defined(a[0].left) by { close(); }
    have defined(a[0].right) by { close(); }
    step();
    close();
}

void to_later(int32* a) {
    owns a[0..3];
} by {
    have defined(a[1]) by { close(); }
    step(memmove, { before: 4u64, after: 0u64 });
    apply(bytes::decode_signed(old(a + 1)));
    apply(bytes::decode_signed(a + 2));
    have defined(a[2]) by { close(); }
    step();
    close();
}

void row(struct rows* r) {
    owns *r;
} by {
    have defined(r->y[0]) by { close(); }
    have defined(r->y[1]) by { close(); }
    step(memmove, { before: 8u64, after: 0u64 });
    apply(bytes::representation_part(r->x as (uint8*), old(r->y as (uint8*)), 8u64, 0u64, 4u64));
    apply(bytes::representation_part(r->x as (uint8*), old(r->y as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(old(&r->y[0])));
    apply(bytes::decode_signed(old(&r->y[1])));
    apply(bytes::decode_signed(&r->x[0]));
    apply(bytes::decode_signed(&r->x[1]));
    have defined(r->x[0]) by { close(); }
    have defined(r->x[1]) by { close(); }
    step();
    close();
}
```

```expect
pass
```
