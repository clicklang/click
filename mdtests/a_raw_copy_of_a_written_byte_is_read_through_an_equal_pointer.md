# A raw copy of a written byte is read through an equal pointer

The copied byte is written, so the destination is too, under either name.

```c filename=t.c
#include <string.h>
unsigned char *id(unsigned char *l);
int f(void) {
    unsigned char s = 3, a[2];
    unsigned char *q = id(a);
    memcpy(a + 1, &s, 1);
    return q[1];
}
```

```click
verifying "t.c";
extern uint8* id(uint8* l) {
    ensures result == l;
}
int32 f() {
    ensures result == result;
}
```

```expect
pass
```
