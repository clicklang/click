# A worker that replaces a written block leaves the new one unwritten

`run` hands over a block whose `int` is written. The worker frees it and stores
a new one, whose `int` it never writes, and `cell` says so. After the join `run`
may not read it.

```c filename=replace.c
#include <pthread.h>
#include <stdlib.h>

struct holder { int *p; };

void *worker(void *a) {
    struct holder *q = a;
    int *n = malloc(4);
    if (n == 0) return NULL;
    free(q->p);
    q->p = n;
    return NULL;
}

int run(struct holder *x) {
    pthread_t t;
    int rc = pthread_create(&t, NULL, worker, x);
    if (rc != 0) return 0;
    pthread_join(t, NULL);
    return x->p[0];
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "replace.c";

resource cell(q: struct holder*) {
    owns *q;
    owns allocation(q->p, 4);
    owns uninitialized(q->p[0..1]);
}

void *worker(void *a) {
    owns cell((a as (struct holder*)));
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); close(); }
        false => { }
    }
    unfold(cell(q));
    step();
    step();
    fold(cell(q));
    step();
    close();
}

int32 run(struct holder* x) {
    consumes *x;
    consumes allocation(x->p, 4);
    consumes x->p[0..1];
    produces cell(x);
    ensures result == result;
} by {
    step();
    fold(cell(x));
    step();
    step();
    step();
    branch {
        true => { step(); close(); }
        false => { }
    }
    step();
    unfold(cell(x));
    step();
    fold(cell(x));
    close();
}
```

```expect
fail: is missing prerequisite (undefined behavior: read of uninitialized storage)
```
