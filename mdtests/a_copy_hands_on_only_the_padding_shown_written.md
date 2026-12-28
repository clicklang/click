# A copy hands on only the padding shown written

The proof shows padding bytes 2 and 3 written, and the read takes byte 1.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
int f(struct record *d, struct record *e) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    memset(e, 0, 8);
    memcpy(d, e, 8);
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
int32 f(struct record* d, struct record* e) {
    owns *d;
    owns *e;
    ensures result == result;
} by {
    step();
    step();
    step();
    step();
    instantiate((0u64..8u64).all(|k| { defined((e as (uint8*))[k]) and (e as (uint8*))[k] == 0u8 }), 2u64);
    instantiate((0u64..8u64).all(|k| { defined((e as (uint8*))[k]) and (e as (uint8*))[k] == 0u8 }), 3u64);
    step();
    step();
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
