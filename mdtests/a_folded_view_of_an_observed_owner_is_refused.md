# A folded view of an observed owner is refused

The view of `q[0..2]` comes from observing `cells(q)`, which `f` owns. `f`
could unfold `cells(q)` and free the memory that `pair` still views.

```c filename=a_folded_view_of_an_observed_owner_is_refused.c
#include <stdlib.h>
int get(int *p, int *q) {
    return *q;
}

int f(int *p, int *q) {
    *p = 0;
    *q = 0;
    free(q);
    return get(p, q);
}
```

```click
resource cells(q: int32*) {
    owns *q;
}

resource pair(p: int32*, q: int32*) {
    owns *p;
    views *q;
}

verifying "a_folded_view_of_an_observed_owner_is_refused.c";

int32 get(int32* p, int32* q) {
    consumes pair(p, q);
} by {
    unfold(pair(p, q));
    step();
    close();
}

int32 f(int32* p, int32* q) {
    consumes *p;
    consumes *q;
    consumes allocation(q, 4);
} by {
    step();
    step();
    fold(cells(q));
    observe(cells(q));
    fold(pair(p, q));
    unfold(cells(q));
    step();
    step();
    step();
    close();
}
```

```expect
fail: body views memory
```
