# A local partly given away and returned is whole again

`take` keeps two bytes of `x` for the length of the call and hands them back
without saying what they hold. The four bytes are again one `int`, which can be
written, and `memcpy` works on part of a local the same way.

```c filename=whole.c
#include <string.h>
void take(void *d);
int f(int y) {
    int x = 1;
    take(&x);
    x = 5;
    memcpy(&x, &y, 2);
    x = 6;
    return x;
}
```

```click
verifying "whole.c";

extern void take(void* d) {
    consumes uninitialized((d as (uint8*))[0..2]);
    produces uninitialized((d as (uint8*))[0..2]);
}

int32 f(int32 y) {
    ensures result == 6;
}
```

```expect
pass
```
