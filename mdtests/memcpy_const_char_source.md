# memcpy accepts a const char source

```c filename=memcpy_const_char_source.c
#include <string.h>
void copy4(char *dst, const char *src) { memcpy(dst, src, 4); }
```

```click
import click::bytes;

verifying "memcpy_const_char_source.c";
void copy4(char* dst, const char* src) {
    views src[0..4];
    owns dst[0..4];
    requires separate(memory(dst[0..4]), memory(src[0..4]));
} by {
    step();
    apply(bytes::copied_bytes(dst as (uint8*), old(src as (uint8*)), 4u64));
    step();
    close();
}
```

```expect
pass
```
