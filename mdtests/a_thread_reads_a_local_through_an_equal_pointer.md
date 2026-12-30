# A thread reads a local through an equal pointer

`r` is known to equal `&x`, so what the thread reads is apart from `t`, which
`pthread_create` writes.

```c filename=t.c
#include <pthread.h>
#include <stddef.h>
int *same(int *q) {
    return q;
}

void* reader(void* p) {
    int v = *(int*)p;
    return NULL;
}

int f(void) {
    pthread_t t;
    int x = 7;
    int *r = same(&x);
    if (pthread_create(&t, NULL, reader, (void*)r) != 0) {
        return 7;
    }
    (void)pthread_join(t, NULL);
    return x;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
int32* same(int32* q) { ensures result == q; }
void* reader(void* p) { views (p as (int32*))[0..1]; }
int32 f() { ensures result == 7; }
```

```expect
pass
```
