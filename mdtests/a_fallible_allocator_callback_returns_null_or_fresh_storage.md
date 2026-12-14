# A fallible allocator callback returns null or fresh storage

The callback's null branch returns zero. On success the caller initializes
and reads one byte, then releases the fresh allocation.

```c filename=alloc.c
#include <stdlib.h>
#include <stddef.h>
typedef void *(*allocator)(size_t);
int allocate(allocator hook) {
    void *raw = hook(8);
    if (!raw) return 0;
    unsigned char *out = (unsigned char*)raw;
    out[0] = 7;
    int result = out[0];
    free(out);
    return result;
}
```

```click
verifying "alloc.c";
contract void *Allocate(uint64 size) {
    requires 0u64 < size and size <= 2147483647u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}
int32 allocate(allocator hook) {
    requires Allocate(hook);
    ensures result == 0 or result == 7;
}
```

```expect
pass
```
