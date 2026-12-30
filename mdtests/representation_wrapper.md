# A verified byte copy forwards the complete pointer representation

```c filename=copy.c
#include <string.h>
void copy(size_t n, const unsigned char *s, unsigned char *d) {
    memcpy(d, s, n);
}
void relay(unsigned char *out, const unsigned char *in, size_t n) {
    copy(n, in, out);
}
int example(void) {
    int x = 42;
    int *p = &x, *q;
    relay((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, sizeof(p));
    return *q;
}
```

```click
import click::bytes;
verifying "copy.c";
void copy(uint64 n, const uint8* s, uint8* d) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}
void relay(uint8* out, const uint8* in, uint64 n) {
    requires n == 0u64 implies out != 0;
    requires n == 0u64 implies in != 0;
    owns uninitialized(out[0..n]);
    views uninitialized(in[0..n]);
    ensures old(representation(in[0..n])) == representation(out[0..n]);
}
int32 example() {
    ensures result == 42;
} by {
    step_until(call(relay, 0).entry);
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
