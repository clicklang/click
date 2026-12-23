# A folded `defined(&q[0])` does not survive a free

While `q` is held the address is defined. After the free it is not, and
unfolding `r` used to state it again, which proved `false`.

```c filename=run.c
#include <stdlib.h>
int f(int *q) { free(q); return 0; }
```

```click
verifying "run.c";

resource r(q: int32*) { fact defined(&q[0]); }

int32 f(int32* q) {
    consumes allocation(q, 4);
    consumes q[0..1];
    ensures result == 7;
} by {
    fold(r(q)); step(); unfold(r(q)); step_until(function.exit); close();
}
```

```expect
fail: cannot claim an element's address
```
