# A fallible allocator returns null or a fresh block

The caller checks the call's returned pointer. The success path owns a byte
range and its allocation. The null path returns without a block to release.

```c filename=fallible_allocation.c
#include <stdlib.h>
void *try_bytes(size_t size);

int probe(void) {
    void *raw = try_bytes(8);
    if (!raw)
        return 0;
    unsigned char *bytes = (unsigned char *)raw;
    bytes[0] = 7;
    int byte = bytes[0];
    free(bytes);
    return byte;
}
```

```click
verifying "fallible_allocation.c";

extern void *try_bytes(uint64 size) {
    requires 0u64 < size and size <= 2147483647u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}

int32 probe() {
    ensures result == 0 or result == 7;
}
```

```expect
pass
```
