# A raw output cannot cover the initialized range beside it

```c filename=bad.c
#include <string.h>
void wipe(unsigned char *d, const unsigned char *s) {
    memcpy(d, s, 2);
}
```

```click
verifying "bad.c";
void wipe(uint8* d, const uint8* s) {
    views uninitialized(s[0u64..2u64]);
    owns uninitialized(d[0u64..1u64]);
    owns d[1u64..2u64];
    ensures true;
}
```

```expect
fail: the function produces `d[1u64..2u64]` as initialized memory, but has not initialized every byte of it
```
