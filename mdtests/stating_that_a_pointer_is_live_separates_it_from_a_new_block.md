# Stating that a pointer is live separates it from a new block

What an author writes where Click can no longer assume a pointer differs from a
new block: `views` or `owns` for a pointer to a live object, and, for a null
pointer, the difference of the addresses before the branch.

```c filename=stating_that_a_pointer_is_live_separates_it_from_a_new_block.c
#include <stdlib.h>

int *make(int n);
void drop(int *p);

int viewed(int *old) {
    int *q = make(2);
    int r = 0;
    if (old == q) {
        r = 1;
    }
    drop(q);
    return r;
}

int owned(int *old) {
    int *q = make(2);
    int r = 0;
    if (old == q) {
        r = 1;
    }
    drop(q);
    return r;
}

int null(int *old) {
    int *q = make(2);
    int r = 0;
    if (old == q) {
        r = 1;
    }
    drop(q);
    return r;
}
```

```click
verifying "stating_that_a_pointer_is_live_separates_it_from_a_new_block.c";

extern int32* make(int32 n) {
    allocates(result, 4);
    produces result[0..1];
    ensures result != 0;
    ensures *result == n;
}

extern void drop(int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
}

int32 viewed(int32* old) {
    views old[0..1];
    ensures result == 0;
}

int32 owned(int32* old) {
    owns old[0..1];
    ensures result == 0;
}

int32 null(int32* old) {
    requires old == 0;
    ensures result == 0;
} by {
    step();
    step();
    step();
    have address(old) != address(q) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
