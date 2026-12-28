# A call at a variable index can borrow one cell and view its neighbour

Taking `a[i]` out of `owns a[0..4]` leaves `a[0..i]` and `a[i + 1..4]`. The
viewed cell lies in one of them, whichever side it is on, whether or not the two
touch, and whether the callee counts elements or bytes. After the call the
pieces join back into `a[0..4]`.

```c filename=shift.c
#include <string.h>

void up_one(int *d);
void down_one(int *d);
void across_a_gap(int *d);

void call_each(int *a, int i) {
    up_one(a + i);
    down_one(a + i);
    across_a_gap(a + i);
}

void shift_down(int *a, int i) {
    memmove(a + i, a + i + 1, 4);
}

void shift_up(int *a, int i) {
    memmove(a + i + 1, a + i, 4);
}

void shift_down_wide(int *a, unsigned long i) {
    memmove(a + i, a + i + 1, 4);
}

void shift_up_wide(int *a, unsigned long i) {
    memmove(a + i + 1, a + i, 4);
}
```

```click
import click::bytes;

verifying "shift.c";

extern void up_one(int32* d) {
  owns d[0..1];
  views d[1..2];
  ensures true;
}

extern void down_one(int32* d) {
  owns d[1..2];
  views d[0..1];
  ensures true;
}

extern void across_a_gap(int32* d) {
  owns d[0..1];
  views d[2..3];
  ensures true;
}

void call_each(int32* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..4];
  ensures true;
} by {
  step();
  step();
  step();
}

void shift_down(int32* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..4];
  ensures true;
} by {
  step(memmove, { before: 0u64, after: 4u64 });
}

void shift_up(int32* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..4];
  ensures true;
} by {
  step(memmove, { before: 4u64, after: 0u64 });
}

void shift_down_wide(int32* a, uint64 i) {
  requires i < 2u64;
  owns a[0u64..4u64];
  ensures true;
} by {
  step(memmove, { before: 0u64, after: 4u64 });
}

void shift_up_wide(int32* a, uint64 i) {
  requires i < 2u64;
  owns a[0u64..4u64];
  ensures true;
} by {
  step(memmove, { before: 4u64, after: 0u64 });
}
```

```expect
pass
```
