# A partial bit-field is not readable after a copy through a character array

A snapshot says which bytes were written. `ready` is one bit of a byte whose
other bits never were, so no law of `click::bytes` says the copy holds it. An
assignment of the struct does copy its written bits.


```c filename=fields.c
#include <string.h>

struct flags { unsigned int ready : 1; unsigned int busy : 1; };

int answer(void) {
    struct flags source;
    struct flags target;
    unsigned char image[sizeof(struct flags)];
    source.ready = 1;
    memcpy(image, &source, sizeof(source));
    memcpy(&target, image, sizeof(target));
    return target.ready;
}
```

```click
verifying "fields.c";
int32 answer() { ensures result == 1; }
```

```expect
fail: read of uninitialized storage
```
