# An open resource does not lend a child its body lost

Observing `outer(s)` lets `f` look into the folded `guarded(s)` it owns. Opening
`outer(s)` ends that: `drop` takes the cell from the body, so the next `*s` is
refused.

```c filename=an_open_resource_does_not_lend_a_child_its_body_lost.c
#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) { int a; drop(s); a = *s; spin(s); return a; }
```

```click
verifying "an_open_resource_does_not_lend_a_child_its_body_lost.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
resource outer(p: int32*) { owns guarded(p); }
int32 f(int32* s) diverges { owns outer(s); } by { step(); observe(outer(s)); observe(guarded(s)); with (outer(s)) { unfold(guarded(s)); step(); step(); step(); fold(guarded(s)); } step_until(function.exit); close(); }
```

```expect
fail: missing resource fact `views s[0]`
```
