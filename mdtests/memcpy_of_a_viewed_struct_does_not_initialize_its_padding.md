# Copying a viewed struct gives no evidence that its padding was written

`views *s` promises written fields. It says nothing about the three padding
bytes after `c`, so the copy does not make them readable in an unwritten
buffer.

```c filename=copy.c
#include <string.h>

struct record { char c; int x; };

int answer(const struct record *s) {
    unsigned char dest[8];
    memcpy(dest, s, 8);
    return dest[1];
}
```

```click
verifying "copy.c";
int32 answer(const struct record* s) { views *s; ensures result == result; }
```

```expect
fail:read of uninitialized storage
```
