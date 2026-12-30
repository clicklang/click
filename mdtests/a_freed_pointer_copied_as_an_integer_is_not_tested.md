# A freed pointer copied as an integer is not converted

The bytes of `w` are those of `m`, so `p` is a pointer to the freed block.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int f(void) {
    int *m = malloc(4);
    if (m == 0) return 0;
    unsigned long w = (unsigned long)m;
    int *p = 0;
    memcpy(&p, &w, 8);
    free(m);
    return (unsigned long)p == 5;
}
```

```click
verifying "t.c";

int32 f() {
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
