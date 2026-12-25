# `memcpy` of a written source leaves bytes past the copy unwritten

The source is fully written, but the copy covers two of the three destination
bytes. Reading the third is still a read of unwritten storage.

```c filename=copy.c
#include <string.h>

void change(unsigned char *p);

int answer(void) {
    unsigned char source[2];
    unsigned char dest[3];
    source[0] = 42;
    source[1] = 7;
    change(source);
    memcpy(dest, source, sizeof(source));
    return dest[2];
}
```

```click
verifying "copy.c";
extern void change(uint8* p) { owns p[0..1]; }
int32 answer() { ensures result == result; }
```

```expect
fail:read of uninitialized storage
```
