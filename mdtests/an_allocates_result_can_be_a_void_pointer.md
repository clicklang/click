# A fresh allocation may be returned through a void pointer

The caller converts the pointer to a byte view and uses the same allocation
authority to free it.

```c filename=void_allocation.c
#include <stdlib.h>
void *new_bytes(size_t size);
int probe(void) {
    void *raw = new_bytes(8);
    unsigned char *p = (unsigned char *)raw;
    p[0] = 7;
    int byte = p[0];
    free(p);
    return byte;
}
```
```click
verifying "void_allocation.c";

extern void *new_bytes(uint64 size) {
    requires 0u64 < size and size <= 2147483647u64;
    ensures result != 0;
    allocates(result, size);
    produces uninitialized((result as (uint8 *))[0u64..size]);
}

int32 probe() { ensures result == 7; }
```

```expect
pass
```
