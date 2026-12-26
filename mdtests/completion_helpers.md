# Forward a successful invocation and collect it in a different helper

A helper can advertise the checked invocation under its own binder. It returns
the status unchanged. The caller gets the cell back in the failure arm or
after the collecting helper receives the live completion.

```c filename=completion_helpers.c
#include <pthread.h>
#include <stddef.h>
struct cell { int value; };
void *worker(void *arg) {
    struct cell *c = arg;
    c->value = 17;
    return NULL;
}
int launch(pthread_t *out, void *job) {
    return pthread_create(out, NULL, worker, job);
}
int wait_for(pthread_t h) {
    return pthread_join(h, NULL);
}
int run(struct cell *c) {
    pthread_t h;
    if (launch(&h, c) != 0) {
        c->value = 9;
        return 9;
    }
    wait_for(h);
    return c->value;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_helpers.c";

void *worker(void *arg) {
    owns (arg as (struct cell *))->value;
    ensures (arg as (struct cell *))->value == 17;
}

int launch(pthread_t *out, void *job) {
    if result == 0 {
        produces pending: completion(*out, worker(job));
    }
} by {
    let { child: started } = step(pthread_create);
    step();
    close();
}

int wait_for(pthread_t h) {
    consumes task: completion(h);
    ensures result == 0;
} by {
    step(pthread_join, { child: task });
    step();
    close();
}

int run(struct cell *c) {
    owns c->value;
    ensures result == 9 or result == 17;
} by {
    step();
    let { pending: writing } = step(launch);
    branch {
        true => {
            step();
            step();
            close();
        }
        false => {}
    }
    step(wait_for, { task: writing });
    step();
    close();
}
```

```expect
pass
```
