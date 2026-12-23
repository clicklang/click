# A freed pointer is not passed to a function applied by its contract

The contract of `nonnull` was proved for a pointer that has a value, and
`free` left `p` without one.

```c filename=freed_pointer_contract_argument_rejected.c
#include <stdlib.h>

int nonnull(int *p) { return p != 0; }

int f(void) {
    int *p = malloc(4);
    if (!p) return 1;
    free(p);
    return nonnull(p);
}
```

```click
verifying "freed_pointer_contract_argument_rejected.c";

int nonnull(int *p) {
    ensures p != 0 implies result == 1;
    ensures p == 0 implies result == 0;
}

int f() { ensures result == 1; }
```

```expect
fail: use of a pointer into a freed allocation
```
