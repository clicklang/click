# A callee cannot unwrite bytes through a folded `uninitialized` clause

`top` writes `a`, lends it folded in a resource that claims nothing about its
bytes, and reads it back. That read relies on no callee leaving unwritten bytes
where its caller wrote, so `junk`, which copies an indeterminate local into the
storage, is refused.

```c filename=a_callee_cannot_unwrite_bytes_through_a_folded_uninitialized_clause.c
#include <string.h>
void junk(int *p) { int u; memcpy(p, &u, 4); }
int top(void) { int a = 1; junk(&a); return a; }
```

```click
import click::c::string;
verifying "a_callee_cannot_unwrite_bytes_through_a_folded_uninitialized_clause.c";
resource Raw(p: int32*) { owns uninitialized(p[0..1]); }
resource Cell(p: int32*) { owns p[0..1]; }
void junk(int32* p) { owns Raw(p); } by { unfold(Raw(p)); step_until(function.exit); fold(Raw(p)); close(); }
int32 top() { ensures result == result; } by { step(); step(); fold(Raw(&a)); step(); unfold(Raw(&a)); step_until(function.exit); close(); }
```

```expect
fail: representation copy with a possibly uninitialized source
```
