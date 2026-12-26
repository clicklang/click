# memmove needs the source byte past the destination

```c filename=move.c
#include <string.h>
void f(unsigned char *p) { memmove(p, p + 1, 3); }
```

```click
verifying "move.c";

void f(uint8* p) {
    owns p[0..3];
} by {
    step(memmove, { before: 0u64, after: 1u64 });
}
```

```expect
fail: cannot supply `views p[3u64..4u64]` at this call
```
