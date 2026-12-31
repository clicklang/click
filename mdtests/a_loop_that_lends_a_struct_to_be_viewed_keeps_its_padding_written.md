# A loop that lends a struct to be viewed keeps its padding written

```c filename=loop.c
#include <string.h>
struct item { int *p; int k; };
void look(const struct item *it);

int f(struct item *a, int n)
{
    unsigned char *bytes = (void *)a;
    memset(a, 0, sizeof(struct item));
    int i = 0;
    while (i < n) {
        look(a);
        i = i + 1;
    }
    return bytes[12];
}
```

`look` only views the struct, so it cannot write its padding. Byte 12 of `a` stays
written in every pass and after the loop.

```click
extern void look(const struct item* it) { views *it; }

verifying "loop.c";

int32 f(struct item* a, int32 n) {
    requires 0 <= n;
    owns *a;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        owns *a;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
