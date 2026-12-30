```c filename=x.c
#include <string.h>
struct o { int *p; int k; };
int f(const struct o *q, int k) {
    struct o a;
    unsigned char *b = (void *)&a;
    int s = 0;
    memset(&a, 0, 16);
    int i = 0;
    while (i < k) {
        memcpy(&a, q, 16);
        i = i + 1;
    }
    s = b[8];
    return 0;
}
```

```click
import click::bytes;
verifying "x.c";
int32 f(const struct o* q, int32 k) {
    views *q;
    requires 0 <= k;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        invariant 0 <= i and i <= k;
        maintain by {
            have defined(q->p) by { close(); }
            have defined(q->k) by { close(); }
            step();
            apply(bytes::representation_part((&a) as (uint8*), at(call(memcpy, 0).entry, q as (uint8*)), 16u64, 0u64, 8u64));
            apply(bytes::representation_part((&a) as (uint8*), at(call(memcpy, 0).entry, q as (uint8*)), 16u64, 8u64, 4u64));
            apply(bytes::decode_pointer(at(call(memcpy, 0).entry, &q->p)));
            apply(bytes::decode_signed(at(call(memcpy, 0).entry, &q->k)));
            apply(bytes::decode_pointer(&a.p));
            apply(bytes::decode_signed(&a.k));
            have defined(a.p) by { close(); }
            have defined(a.k) by { close(); }
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
