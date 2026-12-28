# a free beside many held resources

Every pointer parameter may point into the freed block, so the `free` places
the memory each held `cell` covers outside it. Each cell answers for its own
memory. Comparing every cell's memory with every other cell used to exhaust the
budget of `step()` from 24 cells on.

```c filename=a_free_beside_many_held_resources.c
#include <stdlib.h>
void f(int *b,
    int *u0, int *u1, int *u2, int *u3, int *u4, int *u5, int *u6, int *u7,
    int *u8, int *u9, int *u10, int *u11, int *u12, int *u13, int *u14, int *u15,
    int *u16, int *u17, int *u18, int *u19, int *u20, int *u21, int *u22, int *u23,
    int *u24, int *u25, int *u26, int *u27, int *u28, int *u29, int *u30, int *u31) {
    free(b);
}
```

```click
verifying "a_free_beside_many_held_resources.c";

resource cell(p: int32*) { owns *p; }

void f(int32* b,
    int32* u0, int32* u1, int32* u2, int32* u3, int32* u4, int32* u5, int32* u6, int32* u7,
    int32* u8, int32* u9, int32* u10, int32* u11, int32* u12, int32* u13, int32* u14, int32* u15,
    int32* u16, int32* u17, int32* u18, int32* u19, int32* u20, int32* u21, int32* u22, int32* u23,
    int32* u24, int32* u25, int32* u26, int32* u27, int32* u28, int32* u29, int32* u30, int32* u31) {
    consumes allocation(b, 4);
    consumes b[0..1];
    owns cell(u0); owns cell(u1); owns cell(u2); owns cell(u3); owns cell(u4); owns cell(u5); owns cell(u6); owns cell(u7);
    owns cell(u8); owns cell(u9); owns cell(u10); owns cell(u11); owns cell(u12); owns cell(u13); owns cell(u14); owns cell(u15);
    owns cell(u16); owns cell(u17); owns cell(u18); owns cell(u19); owns cell(u20); owns cell(u21); owns cell(u22); owns cell(u23);
    owns cell(u24); owns cell(u25); owns cell(u26); owns cell(u27); owns cell(u28); owns cell(u29); owns cell(u30); owns cell(u31);
} by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
