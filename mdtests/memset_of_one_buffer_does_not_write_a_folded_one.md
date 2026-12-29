# memset of one buffer does not write a folded one

The bytes `r(a)` holds may still be unwritten.

```c filename=memset_of_one_buffer_does_not_write_a_folded_one.c
#include <string.h>
int f(int *a, int *b) { memset(b, 0, 8); return *a; }
```

```click
verifying "memset_of_one_buffer_does_not_write_a_folded_one.c";
resource r(q: int32*) { owns uninitialized(q[0..1]); }
int32 f(int32* a, int32* b) { owns r(a); owns b[0..2]; ensures result == result; }
```

```expect
fail: read of uninitialized storage
```
