# A copy that reaches past lost bytes writes only what its source holds

`take` loses `a[0]`, which the copy writes again. It also copies `x[1]`, which
was never written, over `a[1]`, which the caller goes on to read.

```c filename=t.c
#include <string.h>
void take(unsigned char *a);
void rewrite(unsigned char *a) {
    unsigned char x[2];
    x[0] = 4;
    a[0] = 1;
    a[1] = 1;
    take(a);
    memcpy(a, x, 2);
}
int after(void) {
    unsigned char b[2];
    b[0] = 7;
    b[1] = 7;
    rewrite(b);
    return b[1];
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void rewrite(uint8* a) {
    owns uninitialized(a[0..2]);
}
int32 after() {
    ensures result >= 0;
}
```

```expect
fail: a call it made returned bytes of it unwritten that the function's caller may have written
```
