# A call owning a range of unknown length needs its bytes

Without `count == 0`, `memset` may write bytes of `slots` that the caller does
not own.

```c filename=clear.c
#include <string.h>
void clear(int **slots, unsigned long *used, unsigned long count) {
    unsigned long left = count;
    memset(slots, 0, left * 8);
    *used = left;
}
```

```click
verifying "clear.c";
void clear(int32** slots, uint64* used, uint64 count) {
    requires slots != 0;
    owns used[0];
    ensures used[0] == count;
}
```

```expect
fail: missing resource fact `owns
```
