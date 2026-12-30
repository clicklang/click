# A stated separation keeps the pointer value it was stated for

`r` is moved to `a[1]` after the proof separated `a[1]` from what `r` pointed to.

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
    int a[3];
    a[0] = 7;
    a[1] = 8;
    a[2] = 9;
    int *r = same(&a[0]); r = same(&a[1]);
    if (pthread_create(&t, NULL, reader, (void*)r) != 0) {
        return 7;
    }
    a[1] = 9;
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
int32 f() { ensures result == 7; } by {
    step(); step(); step(); step(); step(); step(); step(); step(); step(); have separate(memory(a[1..2]), memory(r[0..1])) by { close(); } step(); step();
    branch { true => { step(); close(); } false => { } }

    step(); step(); step(); close();
}
```

```expect
fail: missing resource fact
```
