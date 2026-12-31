# A struct left out of a loop's `owns` clauses keeps its padding written

```c filename=loop.c
#include <string.h>
struct item { int *p; int k; };
void change(struct item *it);

int f(int n)
{
    struct item one;
    struct item two;
    unsigned char *bytes = (void *)&one;
    memset(&one, 0, sizeof(struct item));
    two.p = 0;
    two.k = 1;
    int i = 0;
    while (i < n) {
        change(&two);
        i = i + 1;
    }
    return bytes[12];
}
```

`change` may leave the padding of the struct it owns unwritten. The loop owns only
`two`, so byte 12 of `one` stays written.

```click
extern void change(struct item* it) { owns *it; }

verifying "loop.c";

int32 f(int32 n) {
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        owns two;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
