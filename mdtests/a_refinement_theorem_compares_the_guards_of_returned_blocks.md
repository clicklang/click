# A refinement theorem compares the guards of returned blocks

The explicit route refuses the same mismatch as the automatic one.

```c filename=alloc.c
#include <stdlib.h>
int32 *make(int32 *h) { int32 *p = malloc(4); if (p != 0) { *p = 1; } return p; }
```

```click
verifying "alloc.c";

contract int32* Alloc(int32* h) {
    allocates(result, 4);
    produces result[0..1];
}
int32* make(int32* h) {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
theorem make_is_alloc() {
    ensures Alloc(&make) by { reveal(Alloc(&make)); close(); }
}
```

```expect
fail: contract-refinement proof does not establish `Alloc(&make)`
```
