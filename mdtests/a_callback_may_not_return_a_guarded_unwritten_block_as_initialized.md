# A callback may not return unwritten memory promised initialized

`Alloc` promises the block initialized when there is one, and `make` returns it
unwritten.

```c filename=alloc.c
#include <stdlib.h>
int32 *make(int32 k) { int32 *p = malloc(4); return p; }
```

```click
verifying "alloc.c";

contract int32* Alloc(int32 n) {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
int32* make(int32 k) {
    if result != 0 {
        allocates(result, 4);
        produces uninitialized(result[0..1]);
    }
}
theorem make_is_alloc() {
    ensures Alloc(&make) by { reveal(Alloc(&make)); close(); }
}
```

```expect
fail: returns unwritten memory the target contract promises initialized
```
