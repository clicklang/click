# memcpy of overlapping ranges is refused

```c filename=move.c
#include <string.h>
void f(unsigned char *p, unsigned long n) { memcpy(p, p + 1, n); }
```

```click
verifying "move.c";

void f(uint8* p, uint64 n) {
    requires 1u64 < n;
    requires n < 1000u64;
    owns p[0..n + 1u64];
}
```

```expect
fail: separate(memory(p[0u64..n]), memory((((p + 1) as Pointer) as (uint8 *))[0u64..n]))
```
