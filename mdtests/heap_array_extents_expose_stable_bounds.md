# Typed accesses retain the bounds of a live heap array

The allocation records the element count. Forming a pointer can use the
endpoint. A read or write requires an index smaller than the count. The
proofs use the same strict bound with a symbolic index and a known index.

```c filename=heap_array_extents_expose_stable_bounds.c
#include <stdlib.h>

int32 allocated_endpoint(size_t n, size_t i) {
    int32* p = malloc(n * sizeof(int32));
    if (p == 0) {
        return 0;
    }
    int32* q = p + i;
    free(p);
    return 0;
}

int32 allocated_access(size_t n, size_t i) {
    int32* p = malloc(n * sizeof(int32));
    if (p == 0) {
        return 0;
    }
    p[i] = 7;
    int32 r = p[i];
    free(p);
    return r;
}

int32 symbolic_access(size_t n, size_t i) {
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
verifying "heap_array_extents_expose_stable_bounds.c";

int32 allocated_endpoint(size_t n, size_t i) {
    requires 1u64 <= n and n <= 100u64;
    requires i == 1u64;
    ensures result == 0;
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
    step();
    step() {
        requires 0u64 <= i and i <= n by { rewrite(i, 1u64); close(); }
    }
    step_until(function.exit);
    close();
}

int32 allocated_access(size_t n, size_t i) {
    requires 2u64 <= n and n <= 100u64;
    requires i == 1u64;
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
        requires 0u64 <= i and i < n by { rewrite(i, 1u64); close(); }
    }
    step();
    step() {
        requires 0u64 <= i and i < n by { rewrite(i, 1u64); close(); }
    }
    step_until(function.exit);
    close();
}

int32 symbolic_access(size_t n, size_t i) {
    requires 2u64 <= n and n <= 100u64;
    requires i < n;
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
