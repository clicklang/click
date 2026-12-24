# A three-byte prefix does not establish a pointer

```c filename=copy.c
#include <string.h>
void copy(unsigned char *d, const unsigned char *s, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        d[i] = s[i];
    }
}
int example(void) {
    int x = 42;
    int *p = &x, *q;
    copy((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, 3);
    return *q;
}
```

```click
verifying "copy.c";
void copy(uint8* d, const uint8* s, uint64 n) {
    requires initialized(s[0..n]);
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i <= n;
        invariant representation(d[0..i]) == representation(s[0..i]);
        owns d[0..n];
    }
}
int32 example() {
    ensures result == 42;
}
```

```expect
fail: missing resource fact `views q[0..1]`
```
