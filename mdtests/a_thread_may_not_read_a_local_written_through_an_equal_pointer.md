# A thread may not read a local that is written meanwhile

`r` is known to equal `&x`, so the thread reads `x` while `f` writes it.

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
    x = 8;
    (void)pthread_join(t, NULL);
    return 7;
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
fail: missing resource fact `owns x[0..1]`
```
