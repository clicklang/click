# Forwarding the result preserves both the destination and the copied value

```c filename=return.c
#include <string.h>
unsigned char *copy_bytes(unsigned char *d, const unsigned char *s, size_t n) {
    return memcpy(d, s, n);
}
int example(void) {
    int x = 42;
    int *p = &x, *q;
    unsigned char *r = copy_bytes((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, sizeof(p));
    if (r != (unsigned char *)(void *)&q) return 0;
    return *q;
}
```

```click
import click::bytes;
verifying "return.c";
uint8* copy_bytes(uint8* d, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures result == d;
    ensures representation(d[0..n]) == old(representation(s[0..n]));
    ensures click::bytes::equal(d, 0u64, old(s), 0u64, n);
}
int32 example() {
    ensures result == 42;
} by {
    step_until(call(copy_bytes, 0).entry);
    apply(bytes::decode_pointer(&p));
    have defined((&p)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&q));
    have defined((&q)[0]) by { close(); }
    have q == &x by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
