# A struct assignment from a call changes padding

The source is the value a function returned.

```c filename=copy.c
#include <string.h>

struct s { char a; int b; };
struct s make(int v) {
    struct s r;
    r.a = 1;
    r.b = v;
    return r;
}
int f(struct s *d, const unsigned char *q) {
    unsigned char *p = (unsigned char *)(void *)d;
    memcpy(p + 1, q, 3);
    unsigned char old = p[1];
    *d = make(3);
    return p[1] == old;
}
```

```click
verifying "copy.c";
struct s make(int32 v) {
    ensures result.b == v;
}
int32 f(struct s* d, const uint8* q) {
    views q[0..3];
    owns d[0..1];
    ensures result == 1;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
