# A copy of unwritten bytes writes nothing a call lost

`x[1]` was never written, so `a[1]` still is not after the copy. The caller may
have written it and would read it.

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
fail: the function borrows `uninitialized(a[0..4])`, and a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning
```
