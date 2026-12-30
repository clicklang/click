# `memset` after a call that took a resource is read

`memset` writes `p[0]` and `p[1]` after `use` left them unwritten.

```c filename=memset_after_a_call_that_took_a_resource_is_read.c
#include <string.h>
void use(int *q);
int f(int *p) { use(p); memset(p, 0, 8); return p[1]; }
```

```click
verifying "memset_after_a_call_that_took_a_resource_is_read.c";
resource pair(q: int32*) { owns uninitialized(q[0..2]); }
extern void use(int32* q) { owns pair(q); }
int32 f(int32* p) { consumes uninitialized(p[0..4]); produces uninitialized(p[0..4]); } by { fold(pair(p)); step(); unfold(pair(p)); step(); step_until(function.exit); }
```

```expect
pass
```
