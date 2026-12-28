# A local flag with both rights held ends with its function

`atomic_init` exchanges the flag's storage for a publisher right and a
subscriber right. While `f` holds both, nobody else can use the flag, so the
local may end.

```c filename=a_local_flag_with_both_rights_held_ends_with_its_function.c
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
struct channel { int before; atomic_int ready; int payload; };

int f(void) {
    struct channel c;
    atomic_init(&c.ready, 0);
    return 3;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_local_flag_with_both_rights_held_ends_with_its_function.c";

resource nothing() {
    fact 0 == 0;
}

int32 f() {
    ensures result == 3;
} by {
    step();
    step(atomic_init, { payload: nothing() });
    step();
    close();
}
```

```expect
pass
```
