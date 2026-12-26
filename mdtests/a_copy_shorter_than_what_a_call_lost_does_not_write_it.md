# A copy writes lost bytes only as far as it reaches

`take` loses two bytes and the copy writes one, so `a[1]` stays unwritten. The
caller may have written it and would read it.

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
    memcpy(a, x, 1);
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..2];
    produces uninitialized(a[0..2]);
}
void rewrite(uint8* a) {
    owns uninitialized(a[0..4]);
}
```

```expect
fail: a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning
```
