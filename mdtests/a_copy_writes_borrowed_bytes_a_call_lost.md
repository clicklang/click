# `memcpy` writes borrowed bytes a call lost

`memcpy` promises the source's bytes, so a source that is all written writes
again what `take` handed back unwritten.

```c filename=t.c
#include <string.h>
void take(int *a);
void rewrite(int *a, const int *x) {
    a[0] = 1;
    a[1] = 1;
    take(a);
    memcpy(a, x, 8);
}
```

```click
verifying "t.c";
extern void take(int32* a) {
    consumes a[0..2];
    produces uninitialized(a[0..2]);
}
void rewrite(int32* a, const int32* x) {
    owns uninitialized(a[0..4]);
    views x[0..2];
}
```

```expect
pass
```
