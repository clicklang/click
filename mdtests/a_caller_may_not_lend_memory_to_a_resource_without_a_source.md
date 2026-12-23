# A caller may not lend memory to a resource without a source

`put` only views `y`, and stores it in the slot it returns. Nothing in its
contract says the returned slot borrows from `y`, so `f` could free `y` and then
read it through the slot. The call is refused.

```c filename=a_caller_may_not_lend_memory_to_a_resource_without_a_source.c
#include <stdlib.h>
void put(int **z, int *y) { *z = y; }
int f(int **z, int *y) {
    put(z, y);
    free(y);
    return **z;
}
```

```click
resource slot(z: int32**) { owns *z; views **z; }
verifying "a_caller_may_not_lend_memory_to_a_resource_without_a_source.c";
void put(int32** z, int32* y) {
    owns slot(z);
    views *y;
} by {
    unfold(slot(z));
    step();
    fold(slot(z));
    step_until(function.exit);
    close();
}
int32 f(int32** z, int32* y) {
    owns slot(z);
    consumes *y;
    consumes allocation(y, 4);
}
```

```expect
fail: the produced borrowing composite `slot(z)` needs an explicit borrow source declared with `from`
```
