# `memcpy` replaces initialization only inside the copied span

The first source byte is written. The second is unwritten. The copy keeps
its first byte readable and leaves the destination bytes outside the copy
intact.

```c filename=copy.c
#include <string.h>

int answer(void) {
    unsigned char source[2];
    unsigned char dest[4] = {1, 2, 3, 4};
    source[0] = 42;
    memcpy(dest + 1, source, sizeof(source));
    return dest[0] + dest[1] + dest[3];
}
```

```click
import click::bytes;
verifying "copy.c";
int32 answer() {
    ensures result == 47;
} by {
    step_until(call(memcpy, 0).entry);
    have source[0] == 42u8 by { close(); }
    have defined(source[0]) by { close(); }
    step();
    apply(bytes::representation_part(dest + 1, at(call(memcpy, 0).entry, source), 2u64, 0u64, 1u64));
    apply(bytes::decode_unsigned(at(call(memcpy, 0).entry, source)));
    apply(bytes::decode_unsigned(dest + 1));
    have defined(dest[1]) by { close(); }
    apply(bytes::representation_byte(dest + 1, at(call(memcpy, 0).entry, source), 0u64, 2u64, 0u64));
    have dest[1] == 42u8 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
