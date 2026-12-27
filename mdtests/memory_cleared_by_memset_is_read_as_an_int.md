# Memory cleared by memset is read as an int

Fresh heap storage has no type until a store gives it one, and `memset` stores bytes.

```c filename=memory_cleared_by_memset_is_read_as_an_int.c
#include <stdlib.h>
#include <string.h>
int f(void) { int *o = malloc(4); if (o == 0) { return 0; } memset(o, 0, 4); int r = *o; free(o); return 0; }
```

```click
verifying "memory_cleared_by_memset_is_read_as_an_int.c";
int32 f() { ensures result == 0; }
```

```expect
pass
```
