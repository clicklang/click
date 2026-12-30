# A snapshot does not depend on the cast that names its bytes

`d as (uint8*)` is a view of the whole object `d` points into, and
`(d as Pointer) as (uint8*)` keeps the bounds of `d`. Both name the same
stored bytes, so `memcpy`'s promise proves either, whichever way the C call
converts its arguments.

```c filename=copy.c
#include <string.h>

void implicit(int *d, const int *s) {
    memcpy(d, s, 4);
}

void through_void(int *d, const int *s) {
    memcpy((unsigned char *)(void *)d, (const unsigned char *)(const void *)s, 4);
}

void middle(int *d, const int *s) {
    memcpy(d, s, 4);
}

void equal_pointers(int *d, int *s) {
}
```

```click
import click::bytes;

verifying "copy.c";

void implicit(int32 *d, const int32 *s) {
    owns *d;
    views *s;
    ensures representation(d as (uint8*), 0u64, 4u64)
        == old(representation(s as (uint8*), 0u64, 4u64));
    ensures representation((d as Pointer) as (uint8*), 0u64, 4u64)
        == old(representation((s as Pointer) as (uint8*), 0u64, 4u64));
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

void through_void(int32 *d, const int32 *s) {
    owns *d;
    views *s;
    ensures representation(d as (uint8*), 0u64, 4u64)
        == old(representation(s as (uint8*), 0u64, 4u64));
    ensures representation((d as Pointer) as (uint8*), 0u64, 4u64)
        == old(representation((s as Pointer) as (uint8*), 0u64, 4u64));
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

void middle(int32 *d, const int32 *s) {
    owns *d;
    views *s;
    ensures representation(d as (uint8*), 1u64, 3u64)
        == old(representation(s as (uint8*), 1u64, 3u64));
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    apply(bytes::representation_slice(
        d as (uint8*), old(s as (uint8*)), 0u64, 4u64, 1u64, 3u64));
    step();
    close();
}

void equal_pointers(int32 *d, int32 *s) {
    requires d == s;
    views *d;
    ensures representation(d as (uint8*), 0u64, 4u64)
        == representation((s as Pointer) as (uint8*), 0u64, 4u64);
}
```

```expect
pass
```
