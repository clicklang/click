# memset beside a folded resource with unwritten bytes

`r(a)` stays folded across the call, and its body holds bytes nobody wrote.

```c filename=memset_beside_a_folded_resource_with_unwritten_bytes.c
#include <string.h>
void f(int *a, int *b) { memset(b, 0, 8); }
```

```click
verifying "memset_beside_a_folded_resource_with_unwritten_bytes.c";
resource r(q: int32*) { owns uninitialized(q[0..1]); }
void f(int32* a, int32* b) { owns r(a); owns b[0..2]; }
```

```expect
pass
```
