# memmove of no bytes needs a source

```c filename=move.c
#include <string.h>
void f(unsigned char *p, const unsigned char *q) { memmove(p, q, 0); }
```

```click
verifying "move.c";

void f(uint8* p, const uint8* q) {
    requires p != 0;
    ensures true;
} by {
    step(memmove, { before: 0u64, after: 0u64 });
}
```

```expect
fail: implies q != 0
```
