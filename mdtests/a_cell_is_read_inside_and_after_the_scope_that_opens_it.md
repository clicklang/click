# A cell is read inside and after the scope that opens it

Inside the scope `s` is read and written through the body. Closing the scope
gives the folded resource its read permission back.

```c filename=a_cell_is_read_inside_and_after_the_scope_that_opens_it.c
#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) { int a; a = *s; *s = a; a = *s; return a; }
```

```click
verifying "a_cell_is_read_inside_and_after_the_scope_that_opens_it.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
int32 f(int32* s) { owns guarded(s); ensures result == *s; } by { step(); with (guarded(s)) { step(); step(); } step_until(function.exit); close(); }
```

```expect
pass
```
