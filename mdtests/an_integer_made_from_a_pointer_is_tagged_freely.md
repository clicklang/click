# An integer made from a pointer is tagged and compared with a constant freely

Only a comparison with something that could be another pointer's address owes a
requirement. Nothing here says that `p` is live.

```c filename=t.c
#include <stdint.h>
uintptr_t tag(int *p, uintptr_t bit) {
    return (uintptr_t)p + (bit & 1);
}
int is_null(int *p) {
    return (uintptr_t)p == 0;
}
int round_trip(int *p) {
    return (int *)(uintptr_t)p == p;
}
```

```click
verifying "t.c";

uint64 tag(int32* p, uint64 bit) {
    ensures true;
}

int32 is_null(int32* p) {
    ensures result == 0 or result == 1;
}

int32 round_trip(int32* p) {
    ensures result == 1;
}
```

```expect
pass
```
