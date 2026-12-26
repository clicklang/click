# memmove with a false overlap is refused

With `before` and `after` both zero the call would view no source byte, which
is right only for a move of a range onto itself.

```c filename=move.c
#include <string.h>
void f(unsigned char *p) { memmove(p, p + 1, 3); }
```

```click
verifying "move.c";

void f(uint8* p) {
    owns p[0..4];
} by {
    step(memmove, { before: 0u64, after: 0u64 });
}
```

```expect
fail: precondition clause 4 of `memmove`
```
