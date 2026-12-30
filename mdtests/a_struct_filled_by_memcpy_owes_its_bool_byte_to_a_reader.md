# A struct filled by `memcpy` owes its `_Bool` byte to a reader

`get` views the struct, so its caller proves that the flag's byte is 0 or 1.
The copy leaves a 2 there. GCC at `-O0` returns 0 from `f`.

```c filename=flag_get.c
#include <string.h>

struct s { int a; _Bool b; };

int get(struct s *v) { return v->b; }

int f(void) {
    unsigned char x[8] = {2, 2, 2, 2, 2, 2, 2, 2};
    struct s v;
    memcpy(&v, x, 8);
    int r = get(&v);
    return r == 0 || r == 1;
}
```

```click
import click::bytes;

verifying "flag_get.c";

int32 get(struct s* v) {
    views *v;
    ensures 0 <= result;
    ensures result <= 1;
}

int32 f() {
    ensures result == 1;
} by {
    step_until(call(memcpy, 0).entry);
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined(x[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes(((&v) as Pointer) as (uint8*), at(call(memcpy, 0).entry, x), 8u64));
    apply(bytes::written_part(((&v) as Pointer) as (uint8*), 8u64, 0u64, 4u64));
    apply(bytes::defined_signed(&(&v)->a));
    have defined((&v)->a) by { close(); }
    have defined((((&v) as Pointer) as (uint8*))[4]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: `step()` requires an explicit prerequisite proof (precondition clause 3 of `get`)
```
