# memmove of typed elements with both counts is refused

A call takes source bytes from one side of the destination, never both. The
refusal names that requirement, not the later claim about where the source
ends.

```c filename=move.c
#include <string.h>
void f(int *a) { memmove(a, a + 1, sizeof(int)); }
```

```click
verifying "move.c";

void f(int32* a) {
    owns a[0..2];
} by {
    step(memmove, { before: 4u64, after: 4u64 });
}
```

```expect
fail: precondition clause 4 of `memmove`
```
