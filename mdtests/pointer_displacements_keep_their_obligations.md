# Pointer displacement proofs use the exact resulting index

A chain of displacements keeps the conditions that make its accumulated
index exact. A heap extent uses that index in elements. Subtraction uses
the result of checked negation.

```c filename=pointer_displacements_keep_their_obligations.c
#include <stdlib.h>

int32* three(int32* p, int32 n, int32 first, int32 next, int32 last) {
    int32* q = p + first;
    int32* r = q + next;
    return r + last;
}

int32 allocated_interior(size_t n, int32 first, int32 next) {
    int32* p = malloc(n * sizeof(int32));
    if (p == 0) {
        return 0;
    }
    int32* q = p + first;
    int32* r = q + next;
    free(p);
    return 0;
}

int32* subtract_from_base(int32* data, uint64 n, int64 i) {
    return data - i;
}
```

```click
verifying "pointer_displacements_keep_their_obligations.c";

int32* three(int32* p, int32 n, int32 first, int32 next, int32 last) {
    views p[0..n];
    requires first == 1;
    requires next == 1;
    requires last == -1;
    requires 2 <= n;
    ensures true;
} by {
    step();
    step() {
        requires 0 <= first and first <= n by { rewrite(first, 1); close(); }
    }
    step();
    step() {
        requires defined(first + next) by { rewrite(first, 1); rewrite(next, 1); close(); }
        requires 0 <= ((first + next) as int32) and ((first + next) as int32) <= n by {
            rewrite(first, 1);
            rewrite(next, 1);
            close();
        }
    }
    step() {
        requires defined(((first + next) as int32) + last) by {
            rewrite(first, 1);
            rewrite(next, 1);
            rewrite(last, -1);
            close();
        }
        requires 0 <= ((((first + next) as int32) + last) as int32)
            and ((((first + next) as int32) + last) as int32) <= n by {
            rewrite(first, 1);
            rewrite(next, 1);
            rewrite(last, -1);
            close();
        }
    }
    close();
}

int32 allocated_interior(size_t n, int32 first, int32 next) {
    requires 1u64 <= n and n <= 100u64;
    requires first == 1;
    requires next == -1;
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
        requires 0 <= first and (first as uint64) <= n by { rewrite(first, 1); close(); }
    }
    step();
    step() {
        requires defined(first + next) by { rewrite(first, 1); rewrite(next, -1); close(); }
        requires 0 <= ((first + next) as int32) and (((first + next) as int32) as uint64) <= n by {
            rewrite(first, 1);
            rewrite(next, -1);
            close();
        }
    }
    step_until(function.exit);
    close();
}

int32* subtract_from_base(int32* data, uint64 n, int64 i) {
    views data[0u64..n];
    requires i == -1i64;
    requires 1u64 <= n;
    ensures true;
} by {
    step() {
        requires defined(0i64 - i) by close();
        requires 0i64 <= ((0i64 - i) as int64) and (((0i64 - i) as int64) as uint64) <= n by {
            rewrite(i, -1i64);
            close();
        }
    }
    close();
}
```

```expect
pass
```
