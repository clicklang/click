# `memset` writes a struct's padding

`memset` promises every byte it covers `defined`, padding included.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *s) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    memset(s, 0, sizeof(*s));
    return p[1];
}
```

```click
verifying "padding.c";
int32 f(struct record* s) {
    owns *s;
    ensures result == 0;
} by {
    step();
    step();
    step();
    instantiate((0u64..8u64).all(|k| {
        defined((s as (uint8*))[k]) and (s as (uint8*))[k] == 0u8
    }), 1u64);
    step();
    close();
}
```

```expect
pass
```
