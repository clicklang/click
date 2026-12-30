# A later-word field survives a representation copy through a character array

```c filename=fields.c
#include <string.h>

struct fields { unsigned int prefix : 31, value : 10, other : 12; };

int answer(void) {
    struct fields source;
    struct fields target;
    unsigned char image[sizeof(source)];
    source.value = 257;
    memcpy(image, &source, sizeof(source));
    memcpy(&target, image, sizeof(target));
    unsigned char *bytes = (unsigned char *)&target;
    bytes[5] = 2;
    return target.value == 513 && bytes[4] == 1;
}
```

```click
import click::bytes;
verifying "fields.c";
int32 answer() {
    ensures result == 1;
} by {
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_byte(image, at(call(memcpy, 0).entry, &source as (uint8*)), 8u64, 4u64));
    apply(bytes::representation_byte(image, at(call(memcpy, 0).entry, &source as (uint8*)), 0u64, 8u64, 4u64));
    apply(bytes::representation_byte(image, at(call(memcpy, 0).entry, &source as (uint8*)), 0u64, 8u64, 5u64));
    apply(bytes::representation_byte(image, at(call(memcpy, 0).entry, &source as (uint8*)), 0u64, 8u64, 6u64));
    step();
    apply(bytes::copied_byte(&target as (uint8*), at(call(memcpy, 1).entry, image), 8u64, 4u64));
    apply(bytes::representation_byte(&target as (uint8*), at(call(memcpy, 1).entry, image), 0u64, 8u64, 4u64));
    apply(bytes::representation_byte(&target as (uint8*), at(call(memcpy, 1).entry, image), 0u64, 8u64, 5u64));
    apply(bytes::representation_byte(&target as (uint8*), at(call(memcpy, 1).entry, image), 0u64, 8u64, 6u64));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
