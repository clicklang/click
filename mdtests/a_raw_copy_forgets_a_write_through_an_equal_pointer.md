# A raw copy forgets a write through an equal pointer

The write is recorded under `q`, and `memcpy` puts an unwritten byte over it
under `a`.

```c filename=t.c
#include <string.h>
unsigned char *id(unsigned char *l);
int f(void) {
    unsigned char s, a[2];
    unsigned char *q = id(a);
    q[1] = 1;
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
fail: read of uninitialized storage
```
