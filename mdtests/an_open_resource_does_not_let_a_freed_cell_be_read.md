# An open resource does not let a freed cell be read

`drop` takes the open body of `guarded(s)` and frees it. What the folded
`guarded(s)` let `f` read went with the body, so the next `*s` is refused.

```c filename=an_open_resource_does_not_let_a_freed_cell_be_read.c
#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) { int a; drop(s); a = *s; spin(s); return a; }
```

```click
verifying "an_open_resource_does_not_let_a_freed_cell_be_read.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
int32 f(int32* s) diverges { owns guarded(s); } by { step(); with (guarded(s)) { step(); step(); step(); } step_until(function.exit); close(); }
```

```expect
fail: missing resource fact `views s[0]`
```
