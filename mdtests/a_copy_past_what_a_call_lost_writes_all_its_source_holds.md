# A copy that reaches past lost bytes writes them again when its source is written

`take` loses `a[0]`. Both bytes of `x` were written, so after the copy the caller
can read all of what it lent.

```c filename=t.c
#include <string.h>
void take(unsigned char *a);
void rewrite(unsigned char *a) {
    unsigned char x[2];
    x[0] = 4;
    x[1] = 5;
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
pass
```
