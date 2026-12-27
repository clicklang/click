# A pointer converted before the free keeps its integer

The control for `a_pointer_kept_from_a_free_is_not_converted_to_an_integer.md`:
the conversion uses the pointer while nothing has been freed or allocated. The
integer is an ordinary value afterwards.

```c filename=convert.c
#include <stdint.h>
#include <stdlib.h>
int tag(int *p, int *q) {
    uintptr_t word = (uintptr_t)q;
    free(p);
    return (word & 3) == 0;
}
```

```click
verifying "convert.c";

int32 tag(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
