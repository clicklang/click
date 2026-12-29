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
verifying "move.c";

int32 down() {
    ensures result == 2344;
} by {
    step_until(statement(5).entry);
    step(memmove, { before: 0u64, after: 4u64 });
}

int32 up() {
    ensures result == 1123;
} by {
    step_until(statement(4).entry);
    step(memmove, { before: 4u64, after: 0u64 });
}

int32 over_a_hole() {
    ensures result == 6;
} by {
    step_until(statement(3).entry);
    step(memmove, { before: 0u64, after: 4u64 });
}

int32 padded() {
    ensures result == 7;
} by {
    step_until(statement(3).entry);
    step(memmove, { before: 8u64, after: 0u64 });
}
```

```expect
pass
```
