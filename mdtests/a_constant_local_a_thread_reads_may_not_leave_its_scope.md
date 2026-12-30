# A constant local a thread reads may not leave its scope

No one writes `x`, but its storage ends with the block while the thread may
still read it.

```c filename=t.c
#include <pthread.h>
#include <stddef.h>
void* reader(void* p) {
    int v = *(int*)p;
    return NULL;
}
int f(void) {
    pthread_t t;
    if (1) {
        const int x = 7;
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
verifying "t.c";
void* reader(void* p) { views (p as (int32*))[0..1]; }
int32 f() { ensures result == 0 or result == 1; }
```

```expect
fail: overlaps the live borrow of
```
