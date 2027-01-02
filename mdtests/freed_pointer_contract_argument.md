# A freed pointer is passed to a function applied by its contract

`nonnull` does not own what its argument points to, and the value of `p` is the same after the `free`.

```c filename=freed_pointer_contract_argument.c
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
verifying "freed_pointer_contract_argument.c";

int nonnull(int *p) {
    ensures p != 0 implies result == 1;
    ensures p == 0 implies result == 0;
}

int f() { ensures result == 1; }
```

```expect
pass
```
