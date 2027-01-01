# Equal addresses do not show that a write misses a `calloc` allocation

One object can end where another starts, so `q == x + 1` as C addresses does
not put `q` in `x`. Here `q` is the allocation, and the call writes it.

```c filename=equal_address.c
#include <stdint.h>
#include <stdlib.h>
int *id(int *p) { return p; }
void put(int *a) { *a = 5; }
int at_one_place(int *p, int *q);
int f(void) {
    int x[1];
    x[0] = 0;
    int *p = calloc(1, 4);
    if (!p) return 0;
    int *q = id(p);
    int r = 0;
    if (at_one_place(q, x + 1)) {
        put(q);
        r = p[0];
    }
    free(p);
    return r;
}
```

```click
verifying "equal_address.c";
int32* id(int32* p) { ensures result == p; }
void put(int32* a) { owns *a; ensures *a == 5; }
extern int32 at_one_place(int32* p, int32* q) {
    ensures result != 0 implies address(p) == address(q);
}
int32 f() { ensures result == 0; }
```

```expect
fail: unclosed goal
```
