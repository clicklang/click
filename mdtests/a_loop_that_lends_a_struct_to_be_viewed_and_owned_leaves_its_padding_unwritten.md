# A loop that lends a struct to be viewed and owned leaves its padding unwritten

```c filename=loop.c
#include <string.h>
struct item { int *p; int k; };
void look(const struct item *it);
void change(struct item *it);

int f(struct item *a, int n)
{
    unsigned char *bytes = (void *)a;
    memset(a, 0, sizeof(struct item));
    int i = 0;
    while (i < n) {
        look(a);
        change(a);
        i = i + 1;
    }
    return bytes[12];
}
```

`look` only views the struct, but `change` owns it and may leave its padding
unwritten.

```click
extern void look(const struct item* it) { views *it; }
extern void change(struct item* it) { owns *it; }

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
fail: read of uninitialized storage
```
