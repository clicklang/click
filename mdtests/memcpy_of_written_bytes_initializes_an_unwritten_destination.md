# `memcpy` of a fully written source initializes its destination

`change` may replace `source[0]`, so its value is unknown, but both source
bytes were written. The copy makes both destination bytes readable, although
nothing had written them.

```c filename=copy.c
#include <string.h>

void change(unsigned char *p);

int answer(void) {
    unsigned char source[2];
    unsigned char dest[2];
    source[0] = 42;
    source[1] = 7;
    change(source);
    memcpy(dest, source, sizeof(source));
    return dest[0];
}
```

```click
verifying "copy.c";
extern void change(uint8* p) { owns p[0..1]; }
int32 answer() { ensures result == result; }
```

```expect
pass
```
