# A known heap size keeps its written extent

Both proofs name the original unsigned element count. Knowing its exact
value leaves the same indexed read and write obligations.

```c filename=wide_allocation_equations_keep_the_written_extent.c
#include <stdlib.h>

int32 symbolic_size(size_t n, size_t i) {
    int32* p = malloc(n * sizeof(int32));
    if (p == 0) {
        return 0;
    }
    p[i] = 7;
    int32 r = p[i];
    free(p);
    return r;
}

int32 known_size(size_t n, size_t i) {
    int32* p = malloc(n * sizeof(int32));
    if (p == 0) {
        return 0;
    }
    p[i] = 7;
    int32 r = p[i];
    free(p);
    return r;
}
```

```click
verifying "wide_allocation_equations_keep_the_written_extent.c";

int32 symbolic_size(size_t n, size_t i) {
    requires 3u64 <= n and n <= 100u64;
    requires i == 1u64 or i == 2u64;
    ensures result == 0 or result == 7;
} by {
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    step() {
        requires 0u64 <= i and i < n by close();
    }
    step();
    step() {
        requires 0u64 <= i and i < n by close();
    }
    step_until(function.exit);
    close();
}

int32 known_size(size_t n, size_t i) {
    requires 3u64 <= n and n <= 100u64;
    requires n == 3u64;
    requires i == 1u64 or i == 2u64;
    ensures result == 0 or result == 7;
} by {
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    step() {
        requires 0u64 <= i and i < n by close();
    }
    step();
    step() {
        requires 0u64 <= i and i < n by close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
