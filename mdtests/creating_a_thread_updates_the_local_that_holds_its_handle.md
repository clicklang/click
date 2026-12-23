# Creating a thread updates the local that holds its handle

`pthread_create` writes the handle through `s`, which `id` returned and which
is `&t`. `t` no longer holds 3, so claiming that `run` returns 1 whenever the
create succeeds must fail.

```c filename=handle.c
#include <pthread.h>
#include <stddef.h>

pthread_t *id(pthread_t *p);

void *worker(void *p) {
    int *q = p;
    *q = 5;
    return NULL;
}

int run(int *w) {
    pthread_t t = 3;
    pthread_t *s = id(&t);
    int rc = pthread_create(s, NULL, worker, w);
    if (rc != 0) return 9;
    pthread_join(*s, NULL);
    if (t == 3) return 1;
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "handle.c";

resource cell(q: int32*) {
    owns *q;
    fact 2 <= *q;
}

extern uint64* id(uint64* p) {
    ensures result == p;
}

void *worker(void *p) {
    owns cell((p as (int32 *)));
} by {
    step();
    step();
    unfold(cell(q));
    step();
    fold(cell(q));
    step();
    close();
}

int32 run(int32* w) {
    owns cell(w);
    ensures result == 1 or result == 9;
}
```

```expect
fail: `ensures result == 1 or result == 9` failed
```
