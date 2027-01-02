# An open resource does not keep a block a call freed

`guarded(s)` stays listed while its scope is open, but `drop` took the block out
of the exposed body and freed it. The comparison uses a freed pointer.

```c filename=an_open_resource_does_not_keep_a_block_a_call_freed.c
#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) { int a = 0; drop(s); a = s == 0; spin(s); return a; }
```

```click
verifying "an_open_resource_does_not_keep_a_block_a_call_freed.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by {
    loop diverges { invariant true; }
    step_until(function.exit);
    close();
}
int32 f(int32* s) diverges { owns guarded(s); } by {
    step();
    step();
    with (guarded(s)) {
        step();
        step();
        step();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: returned allocation conflicts with an existing or deallocated identity
```
