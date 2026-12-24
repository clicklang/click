# A struct assignment does not keep `calloc`'s zeros in the padding

`*p = *q` may copy `q`'s padding byte over the zero `calloc` left at `p`.
Compilers copy the whole object, so the byte is 9 here, not 0.

```c filename=padding_zero.c
#include <stdlib.h>
struct S { char c; int b; };
int f(struct S *q) {
    struct S *p = calloc(1, sizeof(struct S));
    if (!p) return 0;
    ((unsigned char *)(void *)q)[1] = 9;
    *p = *q;
    int r = ((unsigned char *)(void *)p)[1];
    free(p);
    return r;
}
```

```click
verifying "padding_zero.c";
int32 f(struct S* q) {
    owns *q;
    ensures result == 0;
}
```

```expect
fail: unclosed goal
```
