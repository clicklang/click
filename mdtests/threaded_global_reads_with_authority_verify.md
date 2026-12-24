# A threaded program reads globals it owns, views or declares constant

A view keeps every other thread from writing `total`, so both reads agree. No
thread can write `limit`, which needs no resource, and `sizeof` reads nothing.

```c filename=threaded_global_reads_with_authority_verify.c
#include <pthread.h>

static int total;
static const int limit = 5;

int get(void) {
    int first;
    first = total;
    return total - first;
}

int read_limit(void) {
    int first;
    first = limit;
    return limit - first;
}

int size(void) {
    return (int)sizeof(total);
}

int start(void) {
    total = 0;
    return get() + total;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "threaded_global_reads_with_authority_verify.c";

int32 get() { views total; ensures result == 0; }
int32 read_limit() { ensures result == 0; }
int32 size() { ensures result == 4; }
int32 start() { owns total; ensures result == 0; }
```

```expect
pass
```
