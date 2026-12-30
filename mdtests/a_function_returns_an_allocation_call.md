# A function returns an allocation call

`return malloc(n);` needs no local of its own. The function's return type gives
the type of the storage when the call has no cast.

```c filename=returned.c
#include <stdlib.h>
int *cast(void) { return (int *)malloc(sizeof(int)); }
int *plain(void) { return malloc(sizeof(int)); }
```

```click
verifying "returned.c";

int32* cast() {
    if result != 0 {
        produces allocation(result, 4);
        produces uninitialized(result[0..1]);
    }
}

int32* plain() {
    if result != 0 {
        produces allocation(result, 4);
        produces uninitialized(result[0..1]);
    }
}
```

```expect
pass
```
