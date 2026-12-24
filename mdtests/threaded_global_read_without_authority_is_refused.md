# A threaded program cannot read a global it does not own or view

`get` reads `total` twice while the worker that `run` started may be writing it
through `p`. The two reads can differ, so `get` does not always return 0. Its
contract names no authority over `total`, so the first read is refused.

```c filename=threaded_global_read_without_authority_is_refused.c
#include <pthread.h>
#include <stddef.h>

static int total;

void *worker(void *argument) {
    int *cell = argument;
    *cell = 7;
    return NULL;
}

int get(void) {
    int first;
    first = total;
    return total - first;
}

int run(int *p) {
    pthread_t thread;
    int difference;
    if (pthread_create(&thread, NULL, worker, p) != 0) {
        return 0;
    }
    difference = get();
    pthread_join(thread, NULL);
    return difference;
}

int start(void) {
    total = 0;
    return run(&total);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "threaded_global_read_without_authority_is_refused.c";

void* worker(void* argument) { owns *(argument as (int32 *)); }
int32 get() { ensures result == 0; }
int32 run(int32* p) { owns *p; ensures result == 0; }
int32 start() { owns total; ensures result == 0; }
```

```expect
fail: missing resource fact `views total
```
