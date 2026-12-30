# Ordinary fields can share a record with allocation-word bit-fields

```c filename=fields.c
#include <string.h>

struct header {
    unsigned char kind;
    unsigned int length : 17;
    unsigned int flags : 9;
    unsigned char checksum;
};

int answer(void) {
    struct header h = { .kind = 9, .length = 1, .flags = 3 };
    unsigned char *checksum = &h.checksum;
    *checksum = 7;
    struct header *p = &h;
    p->length++;
    unsigned char *bytes = (unsigned char *)&h;
    bytes[1] = 19;
    struct header copy = h;
    struct header output;
    memcpy(&output, &copy, sizeof(copy));
    return sizeof(h) == 8 && sizeof(h.kind) == 1 && __builtin_offsetof(struct header, checksum) == 6 &&
           output.kind == 9 && output.length == 19 &&
           output.flags == 3 && output.checksum == 7;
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
    apply(bytes::copied_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 8u64, 0u64));
    apply(bytes::copied_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 8u64, 1u64));
    apply(bytes::copied_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 8u64, 2u64));
    apply(bytes::copied_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 8u64, 3u64));
    apply(bytes::copied_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 8u64, 4u64));
    apply(bytes::copied_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 8u64, 6u64));
    apply(bytes::representation_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 0u64, 8u64, 0u64));
    apply(bytes::representation_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 0u64, 8u64, 1u64));
    apply(bytes::representation_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 0u64, 8u64, 2u64));
    apply(bytes::representation_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 0u64, 8u64, 3u64));
    apply(bytes::representation_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 0u64, 8u64, 4u64));
    apply(bytes::representation_byte(&output as (uint8*), at(call(memcpy, 0).entry, &copy as (uint8*)), 0u64, 8u64, 6u64));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
