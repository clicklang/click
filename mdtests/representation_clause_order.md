# An unrelated snapshot equality cannot hide the declared transfer

The first postcondition uses a provably equal count. Only the second
uses the count that names the borrowed ranges.

```c filename=order.c
#include <string.h>
void transfer(unsigned char *d, const unsigned char *s, size_t n, size_t k) {
    memcpy(d, s, n);
}
int example(void) {
    int x = 42;
    int *p = &x, *q;
    transfer((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, sizeof(p), sizeof(p));
    return *q;
}
```

```click
import click::bytes;
verifying "order.c";
void transfer(uint8* d, const uint8* s, uint64 n, uint64 k) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    requires k == n;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures representation(d[0..k]) == old(representation(s[0..k]));
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}
int32 example() {
    ensures result == 42;
} by {
    step_until(call(transfer, 0).entry);
    apply(bytes::decode_pointer(&p));
    have defined((&p)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&q));
    have defined((&q)[0]) by { close(); }
    have q == &x by { close(); }
    step();
    close();
}
```

```expect
pass
```
