# `defined(&q[3])` is not proved for a pointer whose object is unknown

`g` knows nothing about `q`, so it cannot claim that `&q[3]` is defined. It used
to, and at the call, where `q` is null, the same claim is false: `f` was proved
to return 7.

```c filename=run.c
#include <stdlib.h>
void g(int *q) { }
int f(int *q) { free(q); g(0); return 0; }
```

```click
verifying "run.c";

void g(int32* q) { ensures defined(&q[3]); }

int32 f(int32* q) {
    consumes allocation(q, 4);
    consumes q[0..1];
    ensures result == 7;
}
```

```expect
fail: cannot claim an element's address
```
