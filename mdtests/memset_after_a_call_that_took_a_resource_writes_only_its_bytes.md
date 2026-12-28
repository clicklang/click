# `memset` after a call that took a resource writes only its bytes

`use` takes `p[0..2]` inside `pair`, and `memset` then writes the same bytes. Nothing wrote `p[2]`.

```c filename=memset_after_a_call_that_took_a_resource_writes_only_its_bytes.c
#include <string.h>
void use(int *q);
int f(int *p) { use(p); memset(p, 0, 8); return p[2]; }
```

```click
verifying "memset_after_a_call_that_took_a_resource_writes_only_its_bytes.c";
resource pair(q: int32*) { owns uninitialized(q[0..2]); }
extern void use(int32* q) { owns pair(q); }
int32 f(int32* p) { consumes uninitialized(p[0..4]); produces uninitialized(p[0..4]); } by { fold(pair(p)); step(); unfold(pair(p)); step(); step_until(function.exit); }
```

```expect
fail: read of uninitialized storage
```
