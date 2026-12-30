# memmove carries values across an overlap

Each byte moves as it was before the call, whichever way the ranges overlap,
and an unwritten byte stays unwritten where it lands.

```c filename=move.c
#include <string.h>
struct pair { char tag; int value; };
int down(void) {
    int a[4];
    a[0] = 1; a[1] = 2; a[2] = 3; a[3] = 4;
    memmove(a, a + 1, 12);
    return a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3];
}
int up(void) {
    int a[4];
    a[0] = 1; a[1] = 2; a[2] = 3;
    memmove(a + 1, a, 12);
    return a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3];
}
int over_a_hole(void) {
    int a[3];
    a[0] = 1; a[2] = 3;
    memmove(a, a + 1, 8);
    return a[1] + a[2];
}
int padded(void) {
    struct pair a[2];
    a[1].tag = 1; a[1].value = 7;
    memmove(a, a + 1, 8);
    return a[0].value;
}
```

```click
import click::bytes;

verifying "move.c";

int32 down() {
    ensures result == 2344;
} by {
    step_until(statement(5).entry);
    apply(bytes::representation_shift((a + 1) as (uint8*), 0u64, 4u64));
    apply(bytes::decode_signed(a + 1));
    apply(bytes::representation_shift((a + 1) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(a + 2));
    apply(bytes::representation_shift((a + 1) as (uint8*), 8u64, 4u64));
    apply(bytes::decode_signed(a + 3));
    have defined(a[1]) by { close(); }
    have defined(a[2]) by { close(); }
    have defined(a[3]) by { close(); }
    step(memmove, { before: 0u64, after: 4u64 });
    apply(bytes::representation_slice((a + 0) as (uint8*), at(statement(5).entry, (a + 1) as (uint8*)), 0u64, 12u64, 0u64, 4u64));
    apply(bytes::representation_shift((a + 0) as (uint8*), 0u64, 4u64));
    apply(bytes::decode_signed(a + 0));
    have a[0] == at(statement(5).entry, a[1]) by { close(); }
    have defined(a[0]) by { close(); }
    apply(bytes::representation_slice((a + 0) as (uint8*), at(statement(5).entry, (a + 1) as (uint8*)), 0u64, 12u64, 4u64, 8u64));
    apply(bytes::representation_shift((a + 0) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(a + 1));
    have a[1] == at(statement(5).entry, a[2]) by { close(); }
    have defined(a[1]) by { close(); }
    apply(bytes::representation_slice((a + 0) as (uint8*), at(statement(5).entry, (a + 1) as (uint8*)), 0u64, 12u64, 8u64, 12u64));
    apply(bytes::representation_shift((a + 0) as (uint8*), 8u64, 4u64));
    apply(bytes::decode_signed(a + 2));
    have a[2] == at(statement(5).entry, a[3]) by { close(); }
    have defined(a[2]) by { close(); }
    step_until(function.exit);
    close();
}

int32 up() {
    ensures result == 1123;
} by {
    step_until(statement(4).entry);
    apply(bytes::representation_shift((a + 0) as (uint8*), 0u64, 4u64));
    apply(bytes::decode_signed(a + 0));
    apply(bytes::representation_shift((a + 0) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(a + 1));
    apply(bytes::representation_shift((a + 0) as (uint8*), 8u64, 4u64));
    apply(bytes::decode_signed(a + 2));
    have defined(a[0]) by { close(); }
    have defined(a[1]) by { close(); }
    have defined(a[2]) by { close(); }
    step(memmove, { before: 4u64, after: 0u64 });
    apply(bytes::representation_slice((a + 1) as (uint8*), at(statement(4).entry, (a + 0) as (uint8*)), 0u64, 12u64, 0u64, 4u64));
    apply(bytes::representation_shift((a + 1) as (uint8*), 0u64, 4u64));
    apply(bytes::decode_signed(a + 1));
    have a[1] == at(statement(4).entry, a[0]) by { close(); }
    have defined(a[1]) by { close(); }
    apply(bytes::representation_slice((a + 1) as (uint8*), at(statement(4).entry, (a + 0) as (uint8*)), 0u64, 12u64, 4u64, 8u64));
    apply(bytes::representation_shift((a + 1) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(a + 2));
    have a[2] == at(statement(4).entry, a[1]) by { close(); }
    have defined(a[2]) by { close(); }
    apply(bytes::representation_slice((a + 1) as (uint8*), at(statement(4).entry, (a + 0) as (uint8*)), 0u64, 12u64, 8u64, 12u64));
    apply(bytes::representation_shift((a + 1) as (uint8*), 8u64, 4u64));
    apply(bytes::decode_signed(a + 3));
    have a[3] == at(statement(4).entry, a[2]) by { close(); }
    have defined(a[3]) by { close(); }
    step_until(function.exit);
    close();
}

int32 over_a_hole() {
    ensures result == 6;
} by {
    step_until(statement(3).entry);
    apply(bytes::representation_shift((a + 1) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(a + 2));
    have defined(a[2]) by { close(); }
    step(memmove, { before: 0u64, after: 4u64 });
    apply(bytes::representation_slice((a + 0) as (uint8*), at(statement(3).entry, (a + 1) as (uint8*)), 0u64, 8u64, 4u64, 8u64));
    apply(bytes::representation_shift((a + 0) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(a + 1));
    have a[1] == at(statement(3).entry, a[2]) by { close(); }
    have defined(a[1]) by { close(); }
    step_until(function.exit);
    close();
}

int32 padded() {
    ensures result == 7;
} by {
    step_until(statement(3).entry);
    apply(bytes::representation_shift((a + 1) as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(&a[1].value));
    have defined(a[1].value) by { close(); }
    step(memmove, { before: 8u64, after: 0u64 });
    apply(bytes::representation_slice(a as (uint8*), at(statement(3).entry, (a + 1) as (uint8*)), 0u64, 8u64, 4u64, 8u64));
    apply(bytes::representation_shift(a as (uint8*), 4u64, 4u64));
    apply(bytes::decode_signed(&a[0].value));
    have defined(a[0].value) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
