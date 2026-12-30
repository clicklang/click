# memcpy accepts a const unsigned char source

```c filename=memcpy_const_unsigned_char_source.c
#include <string.h>
void copy4(char *dst, const unsigned char *src) { memcpy(dst, src, 4); }
```

```click
import click::bytes;

verifying "memcpy_const_unsigned_char_source.c";
void copy4(char* dst, const uint8* src) {
    views src[0..4];
    owns dst[0..4];
    requires separate(memory(dst[0..4]), memory(src[0..4]));
} by {
    step();
    apply(bytes::copied_bytes(dst as (uint8*), old(src), 4u64));
    step();
    close();
}
```

```expect
pass
```
