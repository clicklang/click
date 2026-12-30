# An ordinary output borrow cannot hide a copy from an unwritten local

```c filename=hidden.c
#include <string.h>
void clear(unsigned char *d) {
    unsigned char scratch;
    memcpy(d, &scratch, 1);
}
```

```click
verifying "hidden.c";
void clear(uint8* d) {
    owns uninitialized(d[0..1]);
}
```

```expect
fail: a call it made returned bytes of it unwritten that the function's caller may have written
```
