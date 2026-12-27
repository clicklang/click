# A folded resource shows a pointer that every arm owns or makes null live

`kept` owns `*q` whichever arm holds. `boxed` owns it in one arm and says that `q`
is null in the other. The control is
`a_folded_resource_that_owns_a_pointer_in_one_arm_does_not_show_it_live.md`.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int always(int *q, int *p) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
int sometimes(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

spec enum Shape { A, B }

resource kept(q: int32*, p: int32*) {
    field shape: Shape;
    match shape {
        Shape::A => { owns *q; },
        Shape::B => { owns *p; owns *q; },
    }
}

resource boxed(q: int32*) {
    field shape: Shape;
    match shape {
        Shape::A => { fact q == 0; },
        Shape::B => { owns *q; },
    }
}

int32 always(int32* q, int32* p) {
    owns k: kept(q, p);
    ensures result == 0 or result == 1;
}

int32 sometimes(int32* q) {
    owns b: boxed(q);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
