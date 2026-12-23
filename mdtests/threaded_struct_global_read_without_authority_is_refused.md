# A threaded program cannot copy a struct global it does not own or view

Another thread may write `origin` between the two copies, so they can differ.

```c filename=threaded_struct_global_read_without_authority_is_refused.c
#include <pthread.h>

struct point { int x; int y; };
static struct point origin;

int get(void) {
    struct point first;
    struct point second;
    first = origin;
    second = origin;
    return first.x - second.x;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "threaded_struct_global_read_without_authority_is_refused.c";

int32 get() { ensures result == 0; }
```

```expect
fail: missing resource fact `views origin.x`
```
