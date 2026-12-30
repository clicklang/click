# A pointer copied by any function is not compared after the free

The copy in `a[1]` is a pointer to the freed block, whichever function made it.

```c filename=t.c
#include <stdlib.h>
#include <stdint.h>
void mymemcpy(void *d, const void *s, uint64_t n);
int f(int **a) {
    int *m = malloc(4);
    if (m == 0) return 0;
    mymemcpy(&a[1], &m, 8);
    free(m);
    return a[1] == 0;
}
```

```click
import click::bytes;

verifying "t.c";

extern void mymemcpy(uint8 d[], const uint8 s[], uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    consumes uninitialized(d[0..n]);
    produces uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

int32 f(int32** a) {
    owns a[0..2];
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(mymemcpy, 0).entry);
    apply(bytes::decode_pointer(&m));
    have defined((&m)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&a[1]));
    have defined(a[1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
