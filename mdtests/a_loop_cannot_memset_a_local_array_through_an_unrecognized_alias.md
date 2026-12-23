# A loop cannot memset a local array through an unrecognized alias

The range-writing counterpart of
`a_loop_cannot_write_a_local_array_through_an_unrecognized_alias.md`. `f` returns 0.

```c filename=a_loop_cannot_memset_a_local_array_through_an_unrecognized_alias.c
#include <string.h>

int32* same(int32* p) {
    return p;
}

int32 f(int32* m) {
    int32 x[2];
    int32* a;
    int32 i;
    x[0] = 1;
    x[1] = 1;
    a = same(x);
    i = 0;
    while (i < 2) {
        memset(a, 0, 8);
        i = i + 1;
    }
    return x[0];
}
```

```click
verifying "a_loop_cannot_memset_a_local_array_through_an_unrecognized_alias.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 f(int32* m) {
    owns m[0..1];
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: the loop body writes a local object through a pointer
```
