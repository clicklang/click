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
import click::bytes;

verifying "copy.c";
extern void change(uint8* p) { owns p[0..1]; ensures defined(p[0]); }
int32 answer() {
    ensures result == result;
} by {
    step_until(call(memcpy, 0).entry);
    have defined(source[0]) by { close(); }
    step();
    apply(bytes::representation_part(dest, at(call(memcpy, 0).entry, source), 2u64, 0u64, 1u64));
    apply(bytes::decode_unsigned(at(call(memcpy, 0).entry, source)));
    apply(bytes::decode_unsigned(dest));
    have defined(dest[0]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
