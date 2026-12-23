# Callbacks may refine contracts with guarded blocks

`make` returns a block in the same cases as `Alloc`, under another parameter
name. `sure` returns one in every case, which `Alloc` allows.

```c filename=alloc.c
#include <stdlib.h>
int32 *make(int32 *other) { int32 *p = malloc(4); if (p != 0) { *p = 1; } return p; }
int32 *sure(int32 *h);
```

```click
verifying "alloc.c";

contract int32* Alloc(int32* h) {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
int32* make(int32* other) {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
extern int32* sure(int32* h) {
    allocates(result, 4);
    produces result[0..1];
}
theorem make_is_alloc() {
    ensures Alloc(&make) by { reveal(Alloc(&make)); close(); }
}
theorem sure_is_alloc() {
    ensures Alloc(&sure) by { reveal(Alloc(&sure)); close(); }
}
```

```expect
pass
```
