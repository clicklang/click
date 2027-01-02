# An integer with a pointer converted too deep inside it is not compared

Click looks at the first 256 parts of an integer for the pointers it was made from.
Here the conversion is past them. What the comparison owes cannot be stated, so it is
refused, even though `p` is live.

```c filename=t.c
#include <stdint.h>
int f(int *p, uint64_t x) {
    uint64_t u = (uint64_t)p + x;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1; u = u * 3 + 1;
    return u == x;
}
```

```click
verifying "t.c";

int32 f(int32* p, uint64 x) {
    views p[0..1];
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: a pointer converted too deep inside it
```
