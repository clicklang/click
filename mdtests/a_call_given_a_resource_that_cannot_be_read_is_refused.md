# A call given a resource that cannot be read is refused

A 64-bit size is written `cap * 4u64`. `cap * 4` has no value, so nothing says
which block `buf` owns. The call may free it, so the call is refused instead of
being read as one that frees nothing.

```c filename=t.c
#include <stddef.h>
void drop(int *d, size_t cap);
int f(int *d, size_t cap) {
    drop(d, cap);
    return d == 0;
}
```

```click
verifying "t.c";

resource buf(d: int32*, cap: uint64) {
    field v: int32;
    fact 1 <= cap;
    fact cap <= 1000;
    owns allocation(d, cap * 4);
    owns d[0..cap];
}

extern void drop(int32* d, uint64 cap) { consumes h: buf(d, cap); }

int32 f(int32* d, uint64 cap) {
    consumes h: buf(d, cap);
    ensures 0 == 0;
} by {
    step(drop, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: could not read which blocks the given `buf` owns
```
