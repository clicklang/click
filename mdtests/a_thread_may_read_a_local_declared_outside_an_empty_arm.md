# A thread may read a local declared outside an empty arm

The path where `pthread_create` succeeds enters an empty arm. `x` is declared
outside it and lives until the join.

```c filename=a_thread_may_read_a_local_declared_outside_an_empty_arm.c
#include <pthread.h>
#include <stddef.h>
void* reader(void* p) {
    int v = *(int*)p;
    return NULL;
}
int f(void) {
    pthread_t t;
    int x = 7;
    if (1) {
        if (pthread_create(&t, NULL, reader, (void*)&x) != 0) {
            return 0;
        }
    }
    (void)pthread_join(t, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_thread_may_read_a_local_declared_outside_an_empty_arm.c";
void* reader(void* p) { views (p as (int32*))[0..1]; }
int32 f() { ensures result == 0 or result == 1; }
```

```expect
pass
```
