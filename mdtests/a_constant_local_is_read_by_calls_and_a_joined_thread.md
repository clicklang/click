# A constant local is read by calls and a joined thread

Reading a constant local through a pointer, by its own name or an equal one, is
allowed, and so is a thread that is joined before the local's scope ends.

```c filename=t.c
#include <pthread.h>
#include <stddef.h>
int *same(int *q) {
    return q;
}

int get(int *q) {
    return *q;
}

int calls(void) {
    const int k = 1;
    const int a[2] = {2, 3};
    int *r = same((int *)&k);
    int x = get(r);
    int y = get((int *)&k);
    int z = get((int *)a + 1);
    return x + y + z + k;
}

void* reader(void* p) {
    int v = *(int*)p;
    return NULL;
}

int thread(void) {
    pthread_t t;
    const int x = 7;
    if (pthread_create(&t, NULL, reader, (void*)&x) != 0) {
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
int32 get(int32* q) { views q[0..1]; ensures result == q[0]; }
int32 calls() { ensures result == 6; }
void* reader(void* p) { views (p as (int32*))[0..1]; }
int32 thread() { ensures result == 7; }
```

```expect
pass
```
