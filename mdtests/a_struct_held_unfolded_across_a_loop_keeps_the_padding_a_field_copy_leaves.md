# A struct held unfolded across a loop keeps the padding a field copy leaves

```c filename=loop.c
#include <string.h>
struct item { int *p; int k; };

int f(struct item *to, struct item *from, int n)
{
    unsigned char *bytes = (void *)to;
    memset(to, 0, sizeof(struct item));
    int i = 0;
    while (i < n) {
        to->p = from->p;
        to->k = from->k;
        i = i + 1;
    }
    return bytes[12];
}
```

The assignments of the fields do not reach the padding. A loop that held
`held(to)` would know the fields alone, so the proof folds it after the loop.

```click
import click::c::string;

resource held(it: struct item*) { owns *it; }

verifying "loop.c";

int32 f(struct item* to, struct item* from, int32 n) {
    consumes *to;
    produces held(to);
    views *from;
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        owns *to;
        views *from;
    }
    step();
    fold(held(to));
    close();
}
```

```expect
pass
```
