# Collect a worker through two verified calls

The inner helpers save the C status in a local. The outer collector also writes an unrelated cell. Its caller receives that write, the worker’s output and the worker’s return value together.

```c filename=completion_nested.c
#include <pthread.h>
void *worker(void *p) {
    int *cell = p;
    *cell = 17;
    return p;
}
int launch(pthread_t *out, void *p) {
    int rc = pthread_create(out, 0, worker, p);
    return rc;
}
int start(void *job, pthread_t *slot) { return launch(slot, job); }
int wait_for(pthread_t h) {
    int rc = pthread_join(h, 0);
    return rc;
}
int report(int *done, pthread_t h) {
    int rc = wait_for(h);
    *done = 1;
    return rc;
}
int run(int *p, int *done) {
    pthread_t h;
    if (start(p, &h) != 0) return 0;
    report(done, h);
    return *p + *done;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_nested.c";

void *worker(void *p) {
    owns (p as (int32 *))[0..1];
    ensures (p as (int32 *))[0] == 17;
    ensures result == p;
}

int launch(pthread_t *out, void *p) {
    if result == 0 {
        produces child: completion(*out, worker(p));
    }
} by {
    step();
    let { child: actual } = step(pthread_create);
    step();
    step();
    close();
}

int start(void *job, pthread_t *slot) {
    if result == 0 {
        produces writing: completion(*slot, worker(job));
    }
} by {
    let { child: pending } = step(launch);
    step();
    close();
}

int wait_for(pthread_t h) {
    consumes task: completion(h);
    ensures result == 0;
} by {
    step();
    step(pthread_join, { child: task });
    step();
    step();
    close();
}

int report(int *done, pthread_t h) {
    owns *done;
    consumes pending: completion(h);
    ensures *done == 1;
    ensures result == 0;
} by {
    step();
    step(wait_for, { task: pending });
    step();
    step();
    step();
    close();
}

int run(int *p, int *done) {
    owns *p;
    owns *done;
    ensures result == 0 or result == 18;
} by {
    have separate(memory(*done), memory(*p)) by close();
    step();
    let { writing: job } = step(start);
    branch { true => { step(); close(); } false => {} }
    step(report, { pending: job });
    have call(report, 0).completion.result == p by close();
    have *done == 1 by close();
    have *p == 17 by close();
    step();
    close();
}
```

```expect
pass
```
