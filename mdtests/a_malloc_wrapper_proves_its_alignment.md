# A `malloc` wrapper proves its block's alignment

`malloc` returns a 16-byte aligned block, so a wrapper with an `allocates`
contract proves `aligned(result, 16)` and can promise it to its callers.

```c filename=a_malloc_wrapper_proves_its_alignment.c
#include <stdlib.h>
#include <stdint.h>

int64_t *new_counter(void)
{
	int64_t *p = malloc(sizeof(int64_t));

	return p;
}
```

```click
verifying "a_malloc_wrapper_proves_its_alignment.c";

int64* new_counter() {
    if result != 0 {
        allocates(result, 8);
        produces uninitialized(result[0..1]);
    }
    ensures result != 0 implies aligned(result, 16);
}
```

```expect
pass
```
