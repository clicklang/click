# A local a thread reads may not leave its scope through an empty arm

The path where `pthread_create` succeeds enters an empty arm, and `x` dies while
the thread still borrows it.

```c filename=a_local_a_thread_reads_may_not_leave_its_scope_through_an_empty_arm.c
#include <pthread.h>
#include <stddef.h>
void* reader(void* p) {
    int v = *(int*)p;
    return NULL;
}
int f(void) {
    pthread_t t;
    if (1) {
        int x = 7;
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
verifying "a_local_a_thread_reads_may_not_leave_its_scope_through_an_empty_arm.c";
void* reader(void* p) { views (p as (int32*))[0..1]; }
int32 f() { ensures result == 0 or result == 1; }
```

```expect
fail: overlaps the live borrow of
```
