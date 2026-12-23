# A folded `viewable` claim does not survive a free

`r` claims that `q[0]` is live but does not hold it. Folding `r`, freeing `q`
and unfolding `r` used to state the claim again after the free, so `f` was
proved to leave freed memory viewable.

```c filename=release.c
#include <stdlib.h>
void f(int *p, int *q) { free(q); }
```

```click
verifying "release.c";

resource r(p: int32*, q: int32*) {
    owns p[0..1];
    fact viewable(q[0..1]);
}

void f(int32* p, int32* q) {
    owns p[0..1];
    consumes allocation(q, 4);
    consumes q[0..1];
    ensures viewable(q[0..1]);
} by {
    fold(r(p, q));
    step();
    unfold(r(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: fact claims `viewable(q[0..1])` without a covering contained memory resource
```
