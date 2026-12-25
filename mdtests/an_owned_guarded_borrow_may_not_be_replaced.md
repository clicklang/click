# An owned guarded borrow may not be replaced

`put` returns the `slot(z, n)` it was given, but when `n != 0` it now reads
`*y`, which `run` lent for the call and then frees. `get` would read freed
memory.

```c filename=an_owned_guarded_borrow_may_not_be_replaced.c
#include <stdlib.h>

void put(int **z, int *q, int n) {
    if (n != 0) {
        z[0] = q;
    }
}

int get(int **z, int n) {
    return *z[0];
}

int run(int **z, int *y, int n) {
    *y = 42;
    put(z, y, n);
    free(y);
    if (n != 0) {
        return get(z, n);
    }
    return 0;
}
```

```click
resource slot(z: int32**, n: int32) {
    if n != 0 {
        owns z[0];
        views *(z[0]);
    }
}

verifying "an_owned_guarded_borrow_may_not_be_replaced.c";

void put(int32** z, int32* q, int32 n) {
    owns slot(z, n);
    views *q;
} by {
    if n != 0 {
        unfold(slot(z, n));
        step();
        step();
        fold(slot(z, n));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}

int32 get(int32** z, int32 n) {
    requires n != 0;
    consumes slot(z, n);
} by {
    unfold(slot(z, n));
    step();
    close();
}

int32 run(int32** z, int32* y, int32 n) {
    consumes slot(z, n);
    consumes *y;
    consumes allocation(y, 4);
} by {
    step();
    step();
    step();
    branch {
        true => {
            step();
            step();
            close();
        }
        false => { }
    }
    step();
    close();
}
```

```expect
fail: its `views` are under an `if` whose condition is not known at this call
```
