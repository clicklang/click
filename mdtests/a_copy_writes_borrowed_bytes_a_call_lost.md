# `memcpy` writes borrowed bytes a call lost

`memcpy` promises the source's bytes, so a source that is all written writes
again what `take` handed back unwritten.

```c filename=t.c
#include <string.h>
void take(int *a);
void rewrite(int *a, const int *x) {
    a[0] = 1;
    a[1] = 1;
    take(a);
    memcpy(a, x, 8);
}
```

```click
import click::bytes;

verifying "t.c";
extern void take(int32* a) {
    consumes a[0..2];
    produces uninitialized(a[0..2]);
}
void rewrite(int32* a, const int32* x) {
    owns uninitialized(a[0..4]);
    views x[0..2];
} by {
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_signed(&x[0]));
    apply(bytes::decode_signed(&x[1]));
    have defined(x[0]) by { close(); }
    have defined(x[1]) by { close(); }
    step();
    apply(bytes::representation_part(a as (uint8*), at(call(memcpy, 0).entry, x as (uint8*)), 8u64, 0u64, 4u64));
    apply(bytes::representation_part(a as (uint8*), at(call(memcpy, 0).entry, x as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(&a[0]));
    apply(bytes::decode_signed(&a[1]));
    have defined(a[0]) by { close(); }
    have defined(a[1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
