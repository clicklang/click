# A call forgets only the unwritten bytes its resource holds

`use` takes `p[0..2]` inside `pair`. Nothing wrote `p[3]`, which stays outside it.

```c filename=a_call_forgets_only_the_unwritten_bytes_its_resource_holds.c
#include <string.h>
void use(int *q);
int f(int *p) { memset(p, 0, 8); use(p); return p[3]; }
```

```click
verifying "a_call_forgets_only_the_unwritten_bytes_its_resource_holds.c";
resource pair(q: int32*) { owns uninitialized(q[0..2]); }
extern void use(int32* q) { owns pair(q); }
int32 f(int32* p) { consumes uninitialized(p[0..4]); produces uninitialized(p[0..4]); } by { step(); fold(pair(p)); step(); unfold(pair(p)); step_until(function.exit); }
```

```expect
fail: read of uninitialized storage
```
