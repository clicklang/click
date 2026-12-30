# Built-in `<string.h>` and `<stdlib.h>` reach the library contracts

Click supplies its own declaration-only `<string.h>` and `<stdlib.h>` for the
user-space target. They declare exactly the functions Click specifies, so a
program that includes them, rather than declaring the prototypes by hand,
verifies against the same `memcpy` contract and allocation model with no
compiler import. `NULL` comes from either header.

```c filename=builtin_libc_headers.c
#include <stdlib.h>
#include <string.h>

struct pair {
    int a;
    int b;
};

int copy_pair(void) {
    struct pair *src = malloc(sizeof(struct pair));
    if (src == NULL) {
        return -1;
    }
    struct pair *dst = malloc(sizeof(struct pair));
    if (dst == NULL) {
        free(src);
        return -1;
    }
    src->a = 3;
    src->b = 4;
    memcpy((unsigned char *)(void *)dst, (unsigned char *)(void *)src,
           sizeof(struct pair));
    int out = dst->a + dst->b;
    free(src);
    free(dst);
    return out;
}
```

```click
target "x86_64-unknown-linux-gnu";
import click::bytes;
verifying "builtin_libc_headers.c";

int copy_pair() {
    ensures result == 7 or result == -1;
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    have defined(src->a) by { close(); }
    have defined(src->b) by { close(); }
    apply(bytes::decode_signed(&src->a));
    apply(bytes::decode_signed(&src->b));
    step();
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 0).entry, src as (uint8*)), 8u64, 0u64, 4u64));
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 0).entry, src as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(&dst->a));
    apply(bytes::decode_signed(&dst->b));
    have defined(dst->a) by { close(); }
    have defined(dst->b) by { close(); }
    have dst->a == 3 by { close(); }
    have dst->b == 4 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
