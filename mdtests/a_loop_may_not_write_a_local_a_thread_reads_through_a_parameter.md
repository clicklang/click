# A loop may not write a local a thread reads through a parameter

`q` no longer holds the address it was passed, so what the thread views through
it is not memory from before the call. The loop writes `x` while the thread reads
it.

```c filename=t.c
#include <pthread.h>
#include <stddef.h>
void* reader(void* p) {
    int v = *(int*)p;
    return NULL;
}
int f(int *q, int n) {
    pthread_t t;
    int x = 7;
    int i = 0;
    int rc;
    q = &x;
    rc = pthread_create(&t, NULL, reader, (void*)q);
    if (rc != 0) return 0;
    while (i < n) {
        x = i;
        i = i + 1;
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
int32 f(int32* q, int32 n) {
    views q[0..1];
    requires 0 <= n;
    ensures result == 0 or result == 1;
} by {
    step(); step(); step(); step(); step(); step(); step(); step(); step();
    if rc == 0 {
        step_until(loop(0).entry);
        loop { decreases n - i; invariant 0 <= i and i <= n; }
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: missing resource fact `owns x[0..1]`
```
