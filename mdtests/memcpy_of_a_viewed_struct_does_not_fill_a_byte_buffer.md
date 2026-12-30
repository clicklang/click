# A copied struct does not leave a byte buffer initialized

`owns d[0..8]` hands every byte back initialized, and three of them now hold
padding nothing wrote.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

void f(unsigned char *d, const struct record *s) {
    memcpy(d, s, sizeof(*s));
}
```

```click
verifying "padding.c";
void f(uint8* d, const struct record* s) {
    owns d[0..8];
    views *s;
}
```

```expect
fail: the function produces `d[0..8]` as initialized memory, but has not initialized every byte of it
```
