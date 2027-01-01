# Integers apart from a stored one of a new block are compared with any pointer's

In `apart`, `0 < k` shows that `u[k]` is not the cell that holds the new block's
integer. In `over` that cell was overwritten before the read. A table of tags may be
searched for a new block, since no pointer that may be stale was stored in it here.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int apart(uintptr_t *u, int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    u[0] = (uintptr_t)n;
    int d = u[k] == (uintptr_t)q;
    free(n);
    return d;
}
int over(uintptr_t *u, int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    u[0] = (uintptr_t)n;
    u[0] = 0;
    int d = u[k] == (uintptr_t)q;
    free(n);
    return d;
}
int table(uintptr_t *u, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int i = ((uintptr_t)n >> 4) & 3;
    if (u[i] == 0) {
        u[i] = (uintptr_t)n | 1;
    }
    int d = (u[k] & ~(uintptr_t)1) == (uintptr_t)n;
    free(n);
    return d;
}
```

```click
verifying "t.c";

int32 apart(uint64* u, int32* q, int32 k) {
    owns u[0..4];
    requires 0 < k and k < 4;
    views (q as (uint8*))[0..1];
    ensures result == 0 or result == 1;
}

int32 over(uint64* u, int32* q, int32 k) {
    owns u[0..4];
    views (q as (uint8*))[0..1];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}

int32 table(uint64* u, int32 k) {
    owns u[0..4];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
